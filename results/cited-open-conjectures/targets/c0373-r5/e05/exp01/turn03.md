```python
from pathlib import Path
from fractions import Fraction
from math import comb
import importlib.util
import subprocess
import time

root = Path("/tmp/lis_gain_sdr9bg4s")
spec = importlib.util.spec_from_file_location("lis_scan", root / "scan.py")
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)

def hook_tail(n):
    # Squared hook-length dimensions, grouped by first-row lengths n through n-3.
    return [
        1,
        (n-1)**2,
        (comb(n, 2)-n)**2 + comb(n-1, 2)**2,
        (comb(n, 3)-comb(n, 2))**2 + (n*(n-2)*(n-4)//3)**2 + comb(n-1, 3)**2,
    ]

def tail_gain(tail):
    a,b,c,d = tail
    A,B,C = a*a, b*b-a*c, c*c-b*d
    return (Fraction(B*B,A*C)-1)/(Fraction(b*b,a*c)-1)

previous = tail_gain(hook_tail(512))
assert 10**15*previous.numerator//previous.denominator == 2007850618048278
print("minimum for n=342..512, exact:", previous, flush=True)

start = time.monotonic()
seen = []
with subprocess.Popen([str(root/"rows"), "1024", "729", "1024"], stdout=subprocess.PIPE) as proc:
    for line in proc.stdout:
        m,*entries = line.split()
        n = int(m)
        p = [int(x,16) for x in entries]
        assert p[-1:-5:-1] == hook_tail(n)
        depth,count,bad,ties,g = scan.analyze(n,p)
        ratio = Fraction(g[0],g[1])
        if g[2:] == (n,n-1,0):
            assert ratio == tail_gain(hook_tail(n))
        print("n, certification depth, gains compared, nonincreases, unit ratios:",
              n,depth,count,bad,ties,flush=True)
        print("minimizer (n,k,j), floor(1e15*gain), gain below previous minimum:",
              g[2:],10**15*ratio.numerator//ratio.denominator,ratio<previous,flush=True)
        if max(ratio.numerator.bit_length(),ratio.denominator.bit_length()) < 4000:
            print("exact minimum gain:", ratio,flush=True)
        previous = min(previous,ratio)
        seen.append(n)
        print("elapsed seconds:", round(time.monotonic()-start,1),flush=True)
    assert proc.wait() == 0
assert seen == [729,1024]
```
