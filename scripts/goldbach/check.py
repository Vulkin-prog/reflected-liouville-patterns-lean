#!/usr/bin/env python3
"""Check the external proof and its exact application to reflected sign patterns."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from build import HERE, ROOT, WORK, PIN, MATHLIB, REPO, TOP, OPTIONS
from build import capture, digest, manifest, checked_graph, verify, path

RESULTS = ('reflected_moebius','fixed_progressions','all_tight','all_budgets',
           'all_liouville','all_counts','main_11','main_12','main_13','main_14',
           'no_exceptional_primes')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--work',type=Path,default=WORK)
    cli.add_argument('--fresh',action='store_true',
                     help='Replay the combined import closure in a fresh Lean kernel')
    args = cli.parse_args()
    work = args.work.resolve()
    out = work/'build'
    db = manifest()
    graph = checked_graph(work,db)
    def obj(n):
        return out/path(n).with_suffix('.olean')
    for name in db:
        files = [work/'src'/path(name)] + [obj(d) for d in graph[name]]
        verify(obj(name).is_file() and
               all(obj(name).stat().st_mtime_ns >= f.stat().st_mtime_ns for f in files),
               'Rebuild '+name+' with build.py')
    checked = json.loads((ROOT/'docs/validation.json').read_text())['sha256']
    verify(all(digest((ROOT/name).read_bytes()) == h for name,h in checked.items()),
           'Local proof tree differs from the checked source revision')
    os.environ['LEAN_PATH'] = str(out)+os.pathsep+os.environ.get('LEAN_PATH','')
    code = (HERE/'Conclusion.lean.in').read_text(encoding='utf8')
    (work/'Conclusion.lean').write_bytes(code.encode())
    subprocess.run(['lean','--trust=0',*OPTIONS,'-o',str(out/'Conclusion.olean'),'Conclusion.lean'],
                   cwd=work,check=True)
    print('Compiled Conclusion.lean', flush=True)
    names = [TOP]+['ReflectedPatterns.'+n for n in RESULTS]
    content = 'import Conclusion\n'
    content += ''.join('#print axioms '+n+'\n' for n in names)
    (work/'AuditConclusion.lean').write_text(content,encoding='utf8')
    report = capture('lean','--trust=0',*OPTIONS,'AuditConclusion.lean',cwd=work)
    verdicts = {}
    for n in names:
        match = re.search(re.escape("'"+n+"' depends on axioms: ")+r'\[([^\]]+)\]',report)
        verify(match,'No axiom report for '+n)
        deps = sorted(x.strip() for x in match[1].split(','))
        verify(deps == ['Classical.choice','Quot.sound','propext'],
               'Unexpected dependencies for '+n+': '+repr(deps))
        verdicts[n] = deps
    print(report,flush=True)
    if args.fresh:
        subprocess.run(['leanchecker','--fresh','--verbose','Conclusion'],cwd=work,check=True)
    result = dict(lean='v4.37.0-rc2',mathlib=MATHLIB,source=REPO+'/tree/'+PIN,
                  upstream_version='v1.0.2',modules=len(db),
                  upstream_files=len({row['file'] for row in db.values()}),
                  modules_with_line_edits=sum('replace_lines' in row for row in db.values()),
                  manifest_sha256=digest((HERE/'port.json').read_bytes()),
                  local_proofs_sha256=digest((ROOT/'docs/validation.json').read_bytes()),
                  conclusion_sha256=digest(code),axiom_inventory=verdicts,
                  fresh_kernel_replay='leanchecker --fresh --verbose Conclusion' if args.fresh else None,
                  status='accepted',scope='Separate local build of the combined theorem. No Palomar submission.')
    (work/'bridge.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print('Verified. See bridge.json in the chosen work directory.',flush=True)


if __name__ == '__main__':
    main()
