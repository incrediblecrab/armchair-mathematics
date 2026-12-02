```python
from pathlib import Path
import sys, time
from collections import Counter
work = Path("/tmp/chow_pages_4grxi9ql")
sys.path.insert(0, str(work))
import pages as p

(work/"sweep.py").write_text(r'''
from functools import cache
from math import factorial
import sympy as sp

x, u = sp.symbols("x u")

def poly(g):
    return sp.Poly.from_list(list(reversed(g)), x, domain=sp.ZZ)

def disc(g):
    f = poly(g)
    content, f = f.primitive()
    return int(f.discriminant()) * int(content)**(2*f.degree()-2)

def interpolate(values):
    # Return L! times the polynomial sampled at 0,...,L.
    L = len(values)-1
    dif = list(values)
    basis = [1]
    out = [0]*(L+1)
    for k in range(L+1):
        a = dif[0]*(factorial(L)//factorial(k))
        for j,b in enumerate(basis):
            out[j] += a*b
        dif = [v-w for w,v in zip(dif,dif[1:])]
        basis = [v-k*w for v,w in zip([0]+basis,basis+[0])]
    return sp.Poly.from_list(out[::-1], u, domain=sp.ZZ)

def nonnegative_roots(f):
    if f.is_zero:
        raise ArithmeticError("identically zero critical polynomial")
    if f.TC()>0 and all(a>=0 for a in f.all_coeffs()):
        return []  # Descartes isolates the empty set on [0,infinity).
    return [ab for ab,m in f.intervals(inf=0,eps=sp.Rational(1,8))]

def sweep(A,B):
    # A+u*B, u=n_j-2. A matroid gives positive endpoints at
    # every nonnegative integer, and the degree is bounded by d.
    d = len(A)-1
    assert min(A)>0 and min(B)>=0
    at = lambda v: tuple(a+v*b for a,b in zip(A,B))
    L = 2*d-2
    D = interpolate([disc(at(v)) for v in range(L+1)])
    assert D.eval(L+1) == factorial(L)*disc(at(L+1))
    D = D.primitive()[1]
    lc = sp.Poly(B[-1]*u+A[-1],u,domain=sp.ZZ)
    crit = nonnegative_roots(D) + nonnegative_roots(lc)
    # Test every integral boundary and a representative of every
    # open cell containing an integer. The endpoint floors/ceilings
    # also handle exact roots and very narrow cells.
    tests = {0}
    for lo,hi in crit:
        tests.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
    bad = []
    for v in sorted(tests):
        f = poly(at(v))
        sf = f.sqf_part()
        neg = int(sf.count_roots(-sp.oo,0))
        assert f.TC()>0
        if sf.degree()!=neg:
            bad.append((v+2,at(v),sf.degree(),neg))
    return (D.degree(), min(map(int,D.all_coeffs()))>0, len(crit), len(tests), bad)

def marks(m,group,k):
    stab = [g for g in group if g[m]==m]
    return [j for j in range(k) if not (m>>j&1) and
            1<<j == min(g[1<<j] for g in stab)]
''')
import sweep as s
from functools import cache
@cache
def gam(m,n):
    return p.gamma(p.thresholds(m),n)

start=time.monotonic()
hist=Counter()
records=[]
for m in p.reps:
    c=p.thresholds(m)
    for inc in ((0,1,5,32) if m in (15,23) else (0,)):
        # In the matched pair, all four circuit/basis pages have
        # threshold two. Enlarge the same four pages by inc.
        n=tuple(v+1+inc*((m>>i)&1) for i,v in enumerate(c))
        A=gam(m,n)
        for j in s.marks(m,p.group,8):
            n1=tuple(v+int(i==j) for i,v in enumerate(n))
            B=tuple(b-a for a,b in zip(A,gam(m,n1)))
            dd,pos,crit,nt,bad=s.sweep(A,B)
            hist[inc==0,dd,pos,crit,nt]+=1
            records.append((m,n,j,A,B))
            if bad:
                print("NEEDS INDEPENDENT INVERSE",m,n,j,bad,flush=True)
            if inc==32 and j==s.marks(m,p.group,8)[0]:
                n2=tuple(v+11*int(i==j) for i,v in enumerate(n))
                assert gam(m,n2)==tuple(a+11*b for a,b in zip(A,B))
                print("matched ray",m,"page",j,"A",A,"B",B,
                      "disc degree",dd,"positive coefficients",pos,
                      "nonnegative critical roots",crit,flush=True)
import pickle
with (work/"vamos_rays.pkl").open("wb") as f:
    pickle.dump(records,f)
print("hist keys: (minimal other sizes, discriminant degree, all coefficients positive,"
      " nonnegative critical roots, integer samples)",sorted(hist.items()))
print("rays",len(records),"distinct gamma computations",gam.cache_info().misses,
      "seconds",round(time.monotonic()-start,2))
```
