```python
from pathlib import Path
from collections import Counter, deque
from math import gcd
from fractions import Fraction
from shutil import which

print("Local inputs:", sorted(p.name for p in Path.cwd().iterdir())[:100])
print("Available executables:", {x: bool(which(x)) for x in ("gap", "sage", "g++")})

# Euler's formula for n vertices, valency k, and face length f.
# A simple graph of valency >=5 cannot have monogonal or digonal faces.
def types(n, k):
    D = n*k
    if D % 2:
        return []
    ans = []
    for F in range(max(1, D//2-n-200), D//2-n):
        chi = n-D//2+F
        if chi % 2 == 0 and D % F == 0 and D//F >= 3:
            ans.append((1-chi//2, D//F))
    return ans

orders = {}
for k in range(5, 13):
    f0 = next(f for f in range(3, 10) if Fraction(1,2)-Fraction(1,k)-Fraction(1,f)>0)
    nmax = int(200/(Fraction(k,2)-1-Fraction(k,f0)))
    orders[k] = {n: types(n,k) for n in range(k+1,nmax+1) if types(n,k)}
    print("k, possible vertex counts, largest:", k, len(orders[k]), max(orders[k]))

# Explicit census subfamily: r(x)=t*x, l(x)=1-x on Z/n.
# r^(k/2)l is translation by -1. A mirror fixing l and inverting r
# would fix this translation but change its conjugation by r from t to t^-1.
def profile(n, steps):
    D = [-1]*n
    D[0] = 0
    q = deque([0])
    while q:
        x = q.popleft()
        for s in steps:
            y = (x+s)%n
            if D[y]<0:
                D[y]=D[x]+1
                q.append(y)
    assert min(D)==0
    layers = [set() for _ in range(max(D)+1)]
    for x,i in enumerate(D):
        diff = [D[(x+s)%n]-i for s in steps]
        layers[i].add((diff.count(-1),diff.count(1)))
    bad = next((i for i,L in enumerate(layers) if len(L)>1),None)
    if bad is not None:
        return max(D), bad, sorted(layers[bad])
    pairs = [next(iter(L)) for L in layers]
    return max(D), None, (tuple(b for c,b in pairs[:-1]),tuple(c for c,b in pairs[1:]))

counts=Counter()
witness=None
survivors={}
for k in (6,8,10,12):
    for n, gf in orders[k].items():
        for t in range(2,n):
            if gcd(t,n)!=1 or pow(t,k//2,n)!=n-1:
                continue
            steps = tuple(pow(t,j,n) for j in range(k))
            if len(set(steps))!=k:
                continue
            # The face permutation is rl; it sends x to -t*x+t.
            a,b,f=1,0,0
            while True:
                a,b=(-t*a)%n,(t-t*b)%n
                f+=1
                if (a,b)==(1,0):
                    break
            matches=[g for g,F in gf if F==f]
            if not matches:
                continue
            d,bad,res=profile(n,steps)
            counts[k,"marked maps"]+=1
            counts[k,"d>=5"]+=int(d>=5)
            if bad is None:
                counts[k,"DR"]+=1
                if d>=5:
                    survivors.setdefault(res,(k,n,t,matches[0],f))
            elif d>=5:
                counts[k,"first bad layer",bad]+=1
                if witness is None or d>witness[0]:
                    witness=(d,k,n,t,matches[0],f,bad,res)
print("Cyclic affine marked-map counts:",sorted(counts.items()))
print("Largest-diameter rejection (d,k,n,t,g,f,layer,(c,b) values):",witness)
print("Distinct DR arrays of diameter >=5 with representatives:",survivors)
```
