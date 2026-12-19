```python
from pathlib import Path
import runpy

work = Path("/tmp/macdonald_rays_6h5vqjk3")
script = work / "certify_rays_v1.py"
source = r'''
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial, gcd
from pathlib import Path
import gzip, json, time
from sympy import Poly, Rational, symbols

X = symbols("M")
work = Path(__file__).parent
fractions = [(a,b) for b in range(2,7) for a in range(1,b) if gcd(a,b)==1]
assert len(fractions)==11

@cache
def raw(j,p):
    # Coefficients of p! binom(x-j+p,p), in ascending powers of x.
    P = [1]
    for v in range(1,p+1):
        P = [a*(v-j)+b for a,b in zip(P+[0],[0]+P)]
    return tuple(P)

@cache
def powers(u,p):
    return tuple(u**e for e in range(p+1))

def at(P,x):
    y = 0
    for v in reversed(P):
        y = y*x+v
    return y

def one_sign(P):
    return all(v>=0 for v in P) or all(v<=0 for v in P)

def inspect(P,L,R,stats):
    # [L,R] is the integer hull of a fixed activation cell; R=None on the tail.
    # Return the first negative test point, or None, and the number of zeros.
    P = list(P)
    while P and not P[-1]:
        P.pop()
    if not P:
        stats["zero_polynomial_cells"] += 1
        return None, (None if R is None else R-L+1)
    if R==L:
        stats["singleton_cells"] += 1
        v = at(P,L)
        return (L if v<0 else None), int(v==0)
    pts = {L,L+1}
    if R is not None:
        pts.update((R-1,R))
    if one_sign(P):
        stats["descartes_unshifted"] += 1
    else:
        F = P.copy()
        for i in range(1,len(F)):
            for j in range(len(F)-2,i-2,-1):
                F[j] += L*F[j+1]
        if one_sign(F):
            stats["descartes_at_left"] += 1
        else:
            d = len(F)-1
            if R is not None:
                # Coefficients of (1+z)^d P(L+(R-L)z/(1+z)).
                G = [0]*(d+1)
                for i,(v,w) in enumerate(zip(F,powers(R-L,d))):
                    z = v*w
                    for j in range(i,d+1):
                        G[j] += z*comb(d-i,j-i)
            if R is not None and one_sign(G):
                stats["descartes_bounded"] += 1
            else:
                roots = Poly.from_list(P[::-1],X,domain="ZZ").intervals(
                    inf=L,sup=R,eps=Rational(1,4))
                stats["exact_isolations"] += 1
                stats["isolated_roots"] += len(roots)
                for (left,right),mult in roots:
                    for e in (left,right):
                        f = int(e//1)
                        pts.update((f-1,f,f+1,f+2))
    zeros = 0
    for x in sorted(pts):
        if x<L or (R is not None and x>R):
            continue
        v = at(P,x)
        if v<0:
            return x,zeros
        zeros += int(v==0)
    return None,zeros

def search_pair(lam,mu,terms,stats):
    n = sum(lam)
    p = n-1
    fact = factorial(p)
    rows = defaultdict(list)
    for i,j,v in terms:
        rows[i].append((j,v))
    qs = sorted(rows)
    prep = {}
    for i,row in rows.items():
        row.sort()
        js = tuple(j for j,v in row)
        pref = [(0,)*(p+1)]
        for j,v in row:
            pref.append(tuple(x+v*y for x,y in zip(pref[-1],raw(j,p))))
        prep[i] = js,pref

    @cache
    def events(i,u,L):
        js,pref = prep[i]
        scale = powers(u,p)
        j = 0
        out = []
        while j<len(js):
            t = max(L,(js[j]+u-1)//u)
            end = bisect_right(js,t*u,j+1)
            out.append((t,tuple((x-y)*s for x,y,s in zip(pref[end],pref[j],scale))))
            j = end
        return tuple(out)

    sample = (lam==[4,3,2,1] and mu==[3,2,2,2,1])
    stats["pairs"] += 1
    for a,b in fractions:
        L0 = (5+b-1)//b
        for h in range(qs[-1]):
            ev = defaultdict(list)
            ev[L0]
            for i in qs:
                if i>h:
                    break
                for m,vec in events(i,b*(h-i)+a,L0):
                    ev[m].append(vec)
            stops = sorted(ev)
            P = (0,)*(p+1)
            stats["rays"] += 1
            for z,L in enumerate(stops):
                R = stops[z+1]-1 if z+1<len(stops) else None
                if ev[L]:
                    P = tuple(map(sum,zip(P,*ev[L])))
                stats["cells"] += 1
                if R is None:
                    stats["largest_tail_start"] = max(stats["largest_tail_start"],L)
                hit,zeros = inspect(P,L,R,stats)
                if hit is not None:
                    k,d = b*hit,(b*h+a)*hit
                    direct = sum(v*comb(d-k*i-j+p,p) for i,j,v in terms if d>=k*i+j)
                    assert fact*direct==at(P,hit) and direct<0
                    raise ArithmeticError(("HIT",lam,mu,a,b,h,hit,k,d,direct))
                if R is None:
                    stats["identically_zero_tails" if zeros is None else "eventually_positive_tails"] += 1
                    if zeros is not None:
                        stats["integer_zeros_on_nonzero_tails"] += zeros
                else:
                    stats["finite_cell_positive_integers"] += R-L+1-zeros
                    stats["finite_cell_zero_integers"] += zeros
                if stats["rays"]%997==1 or (sample and (a,b,h)==(5,6,5)):
                    for m in {L,R if R is not None else L+11}:
                        k,d = b*m,(b*h+a)*m
                        v0 = sum(v*comb(d-k*i-j+p,p) for i,j,v in terms if d>=k*i+j)
                        assert v0*fact==at(P,m)
                if sample and (a,b,h)==(5,6,5) and R is None:
                    vals = [at(P,L+s) for s in range(p+1)]
                    assert all(v%fact==0 for v in vals)
                    vals = [v//fact for v in vals]
                    newton = []
                    while vals:
                        newton.append(vals[0])
                        vals = [y-x for x,y in zip(vals,vals[1:])]
                    print("sample tail:",lam,mu,"a,b,h,L",a,b,h,L,
                          "Newton coefficients",newton,"A(M=101)",at(P,101)//fact,flush=True)
    events.cache_clear()

def run(ns):
    with gzip.open(work/"strict_B.json.gz","rt") as f:
        data = json.load(f)
    for n in ns:
        stats = Counter()
        start = time.monotonic()
        for lam,mu,terms in data:
            if sum(lam)==n:
                search_pair(lam,mu,terms,stats)
        print("n",n,dict(sorted(stats.items())),"seconds",round(time.monotonic()-start,2),flush=True)
        (work/("ray_counts_%d.json"%n)).write_text(json.dumps(stats))
'''
with script.open("x", encoding="ascii") as f:
    f.write(source)
runpy.run_path(str(script))["run"](range(2,9))
```
