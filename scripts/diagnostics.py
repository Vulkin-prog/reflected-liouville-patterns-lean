"""Reproduce the deposited checks and test every local orientation through 101."""
from pathlib import Path
import hashlib, itertools, json, math, subprocess, sys, tempfile, zipfile
def require(flag, data):
    if not flag:
        raise ArithmeticError(data)
def sha(data):
    return hashlib.sha256(data).hexdigest()

def replay(z):
    raw = Path(z).read_bytes()
    require(sha(raw) == 'cdeeb023cd2d125e3f1fa1e6ea0a60b665f8fcada36fcdfbce928b9f0b17432a', 'unexpected source')
    stem = 'reflected_liouville_patterns_publication_sources/finite_diagnostics'
    with zipfile.ZipFile(z) as archive:
        code = archive.read(stem+'.py')
        expected = archive.read(stem+'_results.json')
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)/'finite_diagnostics.py'
        p.write_bytes(code)
        output = subprocess.check_output([sys.executable, '-I', str(p)], cwd=d)
    require(output == expected, 'Zenodo output mismatch')
    return dict(matches_bytes=True, output_sha256=sha(output), code_sha256=sha(code), checks=json.loads(output)['checks'])

def local():
    tests = zeros = negative = 0
    low = {}
    # Differences depend only on divisibility by p and by p^2.
    for p in range(2,102):
        if any(p % q == 0 for q in range(2,math.isqrt(p)+1)):
            continue
        D = p*p
        low[p] = D
        for s,t in itertools.product((1,-1),repeat=2):
            left = [0 if i==0 else -s if i%p==0 else 1 for i in range(D)]
            right = [0 if i==0 else -t if i%p==0 else 1 for i in range(D)]
            for N in range(D):
                # Outside these two progressions both local factors are one.
                positions = list(range(0,D,p))
                if N%p:
                    positions.extend(range(N%p,D,p))
                val = D-len(positions)+sum(left[n]*right[(N-n)%D] for n in positions)
                if p==2 and N%2:
                    zeros += (val==0)
                    val = sum(left[n]*right[(N-n)%D] for n in range(0,D,2))
                    formula = -s
                elif N%p:
                    formula = D-2*p-(s+t)*(p-1)
                else:
                    formula = D-p+s*t*(p-1-(N!=0))
                require(val==formula and val!=0,(p,s,t,N,val,formula))
                low[p] = min(low[p],abs(val))
                tests += 1
                negative += (val<0)
    return dict(complete_periods=tests,negative=negative,zeros_without_odd_total_rule=zeros,min_abs_numerator=low)

if __name__=='__main__':
    print(json.dumps(dict(deposit=replay(sys.argv[1]), independent=local()),indent=2))
