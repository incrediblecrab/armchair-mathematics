```python
from pathlib import Path
from math import comb, factorial
import sys, time
import sympy as sp
from sympy.polys.euclidtools import dup_discriminant

w = Path("chow_freeprod_gsbnwolo").resolve()
print("saved tables", (w/"tables9.json").is_file(), flush=True)
sys.path.insert(0, str(w))
from fp import table, at, direct, whole

def power_coeff(values):
    # Return D! times the ordinary coefficients from values at 0,...,D.
    D = len(values)-1
    row = list(values)
    newton = []
    while row:
        newton.append(row[0])
        row = [b-a for a,b in zip(row,row[1:])]
    P = [newton[-1]]
    for j in reversed(range(D)):
        P = [newton[j]*(factorial(D)//factorial(j))-j*P[0]] + [
            P[i-1]-j*P[i] for i in range(1,len(P))
        ] + [P[-1]]
    while len(P)>1 and not P[-1]:
        P.pop()
    return P

def sturm(g):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(list(reversed(g)),x,domain=sp.ZZ).sqf_part()
    seq = [f, f.diff()]
    while seq[-1].degree()>0:
        b = seq[-1]
        rem = -seq[-2].prem(b if b.LC()>0 else -b)
        assert not rem.is_zero
        seq.append(rem.primitive()[1])
    def changes(v):
        v = [c>0 for c in v if c]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return f.degree(),tuple(changes(v) for v in (
        [p.LC()*(-1)**p.degree() for p in seq],
        [p.TC() for p in seq], [p.LC() for p in seq]))

q,a,s,h = 9,15,1,1
T = table(q,a,s,h)
clock = time.monotonic()
for u in (3,5,6,7):
    n=s+u
    B=max(j for i,j in T if i<=n)
    d=(a+s+h-1)//2
    D=(2*d-2)*B
    gs=[at(T,n,h+1+y) for y in range(D+2)]
    assert all(len(g)==d+1 and g[-1]>0 for g in gs)
    samples=[int(dup_discriminant(list(reversed(g)),sp.ZZ)) for g in gs]
    diagnostics=[]
    for vals,k in (([g[0] for g in gs],B),([g[-1] for g in gs],B),(samples,D)):
        P=power_coeff(vals[:k+1])
        assert sum(c*(k+1)**i for i,c in enumerate(P))==factorial(k)*vals[k+1]
        diagnostics.append((len(P)-1,sum(c<0 for c in P),sum(c==0 for c in P),P[0]>0))
    print("q,a,s,h,u", (q,a,s,h,u), "degree/negative/zero/positive-at-origin",
          diagnostics, "Gamma endpoint sqf/Sturm", sturm(gs[0]),
          "seconds",round(time.monotonic()-clock,2),flush=True)
    if u==3:
        H=direct(q,a,s,h,n,h+5)
        assert H==whole(gs[4],a+s+h-1)
        print("integer (u,v)=(3,5), Gamma ascending",gs[4],
              "direct H* sqf/Sturm",sturm(H),flush=True)
```
