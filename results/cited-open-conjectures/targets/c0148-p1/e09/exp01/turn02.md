```python
from pathlib import Path
import sys, pickle, gzip, shutil, ctypes.util
from fractions import Fraction
from functools import cache
from itertools import accumulate
from math import factorial, prod, lcm

work = Path("wilson4-gytu3p2h").resolve()
sys.path.insert(0, str(work))
import search4 as s

print("Native arithmetic availability:", shutil.which("cc"), ctypes.util.find_library("gmp"), flush=True)

@cache
def chi(la, rho):
    if not rho:
        return int(not la)
    h = len(la)
    beads = {x+h-1-i for i,x in enumerate(la)}
    r = rho[0]
    ans = 0
    for b in beads:
        a = b-r
        if a < 0 or a in beads:
            continue
        moved = sorted((beads-{b}) | {a}, reverse=True)
        nu = tuple(v for i,y in enumerate(moved) if (v := y-h+1+i))
        ans += (-1)**sum(a<c<b for c in beads) * chi(nu, rho[1:])
    return ans

def eval23(x):
    return sum(3**b * sum(int(c)*2**a for a,c in enumerate(s.split(z,s.H)))
               for b,z in enumerate(s.split(x,s.H*s.M)))

def orthogonality(table,n):
    rhos = s.parts(n,n)
    weights = []
    for rho in rhos:
        z = prod(a**k*factorial(k) for a,k in s.Counter(rho).items())
        weights.append(prod(Fraction(2**a-1,3**a-1) for a in rho)/z)
    D = lcm(*(w.denominator for w in weights))
    weights = [int(D*w) for w in weights]
    previous = []
    for mu, row in table.items():
        co = {la:eval23(x) for la,x in row.items()}
        assert co[mu] == prod(1-2**a*3**b for (a,b),m in s.cfac(mu).items() for _ in range(m))
        ch = [sum(x*chi(la,rho) for la,x in co.items()) for rho in rhos]
        assert all(sum(a*b for a,b in zip(ch,other))==0 for other in previous)
        previous.append([a*w for a,w in zip(ch,weights)])
    return len(previous)*(len(previous)-1)//2

def census(n):
    rows = [(m,list(accumulate(m))+[n]*n) for m in s.parts(n) if m[0]==4 and len(m)>=4]
    pairs = triples = 0
    for mu,pre in rows:
        for la in s.parts(n):
            if n-len(la)<5 or any(x>y for x,y in zip(accumulate(la),pre)):
                continue
            dmin = max((a+len(la)-i-1)//(len(la)-i) for i,a in enumerate(mu))
            pairs += 1
            triples += max(0,2*n-dmin+1)
    return len(rows), sum(len(set(m))==4 for m,_ in rows), pairs, triples

print("Scope (n: shapes, all-four shapes, dominated pairs, eligible triples):",
      {n:census(n) for n in range(12,23)}, flush=True)
past = {():{():s.ONE}}
for n in range(1,17):
    tic = s.monotonic()
    table = s.degree(n,past)
    past.update((m,row) for m,row in table.items() if m[0]<=3)
    if n==12:
        print("n=12 exact off-diagonal (2.1) checks at (2,3):", orthogonality(table,n), flush=True)
    if n>=12:
        with gzip.open(work/f"table{n}.pkl.gz","wb",compresslevel=1) as f:
            pickle.dump(table,f,protocol=5)
        build = s.monotonic()-tic
        if n>12:
            print("n",n,s.scan(n,table),"build+save",round(build,2),
                  "scan",round(s.monotonic()-tic-build,2),flush=True)
with gzip.open(work/"past16.pkl.gz","wb",compresslevel=1) as f:
    pickle.dump(past,f,protocol=5)
```
