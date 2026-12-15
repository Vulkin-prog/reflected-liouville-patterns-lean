#!/usr/bin/env python3
"""Reconstruct and build the 4.37.0-rc2 port of the all-integer Möbius proof.

Use lake env python3 scripts/goldbach/build.py from the project root.
See README.md for upstream credits, resource requirements and audit steps.
"""
import argparse
import concurrent.futures as cf
from functools import lru_cache
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
WORK = ROOT / '.lake' / 'goldbach'
PIN = 'ed8973cdab5372e520a9be0f301d96791eddc615'
MATHLIB = '0c200c9b54fe785fbaeea52be8f47c60245788bc'
REPO = 'https://github.com/Goldbach-Proofs/binary-goldbach-chowla'
TOP = 'Conjectures.Goldbach.KcTargetThm15TwoMoebiusAllN'
OPTIONS = ['-j1', '--tstack=400000', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-DmaxSynthPendingDepth=3', '-DmaxHeartbeats=4000000', '-Dpp.unicode.fun=true']


def verify(test, why):
    if not test:
        raise RuntimeError(why)


def capture(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def digest(s):
    return hashlib.sha256(s if isinstance(s, bytes) else s.encode()).hexdigest()


def path(name):
    verify(re.fullmatch(r"[\w.']+", name) and '..' not in name, 'Invalid module name')
    return Path(*name.split('.')).with_suffix('.lean')


def manifest():
    verify('version 4.37.0-rc2' in capture('lean','--version'), 'Wrong Lean toolchain')
    verify(capture('git','rev-parse','HEAD',cwd=ROOT/'.lake/packages/mathlib') == MATHLIB,
           'Mathlib revision mismatch')
    data = json.loads((HERE/'port.json').read_text(encoding='utf8'))
    verify(data['commit'] == PIN and data['repository'] == REPO, 'Wrong port manifest')
    return data['modules']


def source(work, src):
    if src is None:
        src = work/'upstream'
        if not (src/'.git').exists():
            src.mkdir(parents=True, exist_ok=True)
            subprocess.run(['git','init','--quiet'], check=True, cwd=src)
        if subprocess.run(['git','cat-file','-e',PIN+'^{commit}'], cwd=src,
                          stderr=subprocess.DEVNULL).returncode:
            subprocess.run(['git','fetch','--depth=1',REPO+'.git',PIN], check=True, cwd=src)
        # Populate only a new checkout. Never switch an existing working tree.
        if subprocess.run(['git','rev-parse','--verify','--quiet','HEAD'], cwd=src,
                          stdout=subprocess.DEVNULL).returncode:
            subprocess.run(['git','checkout','--quiet','--detach',PIN], cwd=src, check=True)
    verify(capture('git','rev-parse','HEAD',cwd=src) == PIN, 'Wrong revision of upstream')
    return src


def split_lemma(text):
    lines = text.splitlines(keepends=True)
    verify(lines[46].startswith('alias q5'), 'Unexpected long module layout')
    start, previous = 0, ''
    sections = ['LargeShift'+s for s in 'ABCDE'] + ['MoebiusShiftedPrimesLargeShift']
    for name, stop in zip(sections, [6203,13368,16079,22917,26247,len(lines)]):
        prefix = ('import Conjectures.Goldbach.'+previous+'\n'+''.join(lines[3:46])) if start else ''
        yield name, prefix+''.join(lines[start:stop])
        start, previous = stop, name


def regenerate(work, src, db):
    sections = {}
    for name, row in db.items():
        f = src/row['file']
        verify(f.resolve().is_relative_to(src.resolve()), 'Invalid input path')
        raw = f.read_bytes()
        verify(digest(raw) == row['original_sha256'], 'Input mismatch for '+name)
        txt = raw.decode('utf8').replace('\r\n','\n').replace('\r','\n')
        if f.name == 'MoebiusShiftedPrimesLargeShift.lean':
            if not sections:
                sections = dict(split_lemma(txt))
            txt = sections[name.split('.')[-1]]
        lines = txt.splitlines(keepends=True)
        for start, length, replacement in reversed(row.get('replace_lines', [])):
            lines[start:start+length] = [replacement]
        txt = ''.join(lines)
        verify(digest(txt) == row['lean_sha256'], 'Port mismatch for '+name)
        target = work/'src'/path(name)
        target.parent.mkdir(exist_ok=True, parents=True)
        if not target.exists() or target.read_bytes() != txt.encode():
            target.write_bytes(txt.encode())
    print('Reconstructed and verified', len(db), 'modules from', PIN, flush=True)


def checked_graph(work, db):
    graph = {}
    for name, row in db.items():
        code = (work/'src'/path(name)).read_bytes()
        verify(digest(code) == row['lean_sha256'], 'Wrong generated file '+name)
        deps = re.findall(r'^\s*import\s+([\w.]+)', code.decode(), re.M)
        graph[name] = {x for x in deps if not x.startswith('Mathlib')}
        verify(graph[name] <= db.keys(), 'Unlisted dependency '+name)
    seen = set()
    pending = [TOP]
    while pending:
        n = pending.pop()
        if n not in seen:
            seen.add(n)
            pending.extend(graph[n])
    verify(seen == db.keys(), 'Unexpected dependency closure')
    return graph


def build(work, graph, jobs):
    out, src, logs = work/'build', work/'src', work/'logs'
    for p in [out, logs]:
        p.mkdir(exist_ok=True)
    env = os.environ.copy()
    env['LEAN_PATH'] = str(out)+os.pathsep+env.get('LEAN_PATH','')
    def obj(name):
        return out/path(name).with_suffix('.olean')
    def compile_one(name):
        dest = obj(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        log = logs/(name+'.log')
        with log.open('w') as f:
            r = subprocess.run(['lean',*OPTIONS,'-o',str(dest),str(path(name))],
                               stdout=f, stderr=subprocess.STDOUT,cwd=src,env=env)
        if r.returncode:
            if dest.exists():
                dest.replace(dest.with_suffix('.incomplete'))
            raise RuntimeError('Compilation failed, see '+str(log))
    def ready(n):
        files = [src/path(n)] + [obj(d) for d in graph[n]]
        return obj(n).exists() and obj(n).stat().st_mtime_ns >= max(f.stat().st_mtime_ns for f in files)
    def large(n):
        return (src/path(n)).stat().st_size > 250000
    children = {n: set() for n in graph}
    for n, deps in graph.items():
        for d in deps:
            children[d].add(n)
    @lru_cache(None)
    def rank(n):
        return 1 + max([rank(k) for k in children[n]]+[0])
    done, busy = set(), {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while len(done) != len(graph):
            opts = sorted((n for n in graph if n not in done and n not in busy.values()
                           and graph[n] <= done), key=lambda n: (-rank(n),n))
            cached = False
            for name in opts:
                if ready(name):
                    done.add(name)
                    cached = True
                    continue
                if len(busy) >= jobs:
                    break
                if large(name) and any(large(other) for other in busy.values()):
                    continue
                print('Compiling', name, flush=True)
                busy[pool.submit(compile_one,name)] = name
            if cached:
                continue
            verify(busy, 'Dependency cycle')
            for future in cf.wait(busy,return_when=cf.FIRST_COMPLETED).done:
                future.result()
                done.add(busy.pop(future))
    print('Complete:',len(done),'upstream Lean modules',flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work',type=Path,default=WORK)
    cli.add_argument('--src',type=Path,help='Optional local clone at the pinned revision')
    cli.add_argument('--jobs',type=int,default=2)
    cli.add_argument('--prepare-only',action='store_true')
    args = cli.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True,exist_ok=True)
    db = manifest()
    regenerate(work,source(work,args.src),db)
    graph = checked_graph(work,db)
    if not args.prepare_only:
        build(work,graph,args.jobs)


if __name__ == '__main__':
    main()
