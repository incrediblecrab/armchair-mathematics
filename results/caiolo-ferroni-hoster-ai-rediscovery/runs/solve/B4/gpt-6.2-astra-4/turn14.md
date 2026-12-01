```python
from functools import cache
from itertools import combinations, permutations, product, accumulate
from collections import defaultdict, Counter
from math import comb
import sympy as sp

# Enumerate simple matroids of rank at most three by their lines of size >=3.
@cache
def canon(m, lines):
    if len(lines) <= 1:
        return tuple((1 << L.bit_count()) - 1 for L in lines)
    colors = [0]*m
    while True:
        sig = [(colors[i], tuple(sorted(tuple(sorted(colors[j] for j in range(m) if L >> j & 1))
                                        for L in lines if L >> i & 1))) for i in range(m)]
        cmap = {s:j for j,s in enumerate(sorted(set(sig)))}
        new = [cmap[s] for s in sig]
        if new == colors: break
        colors = new
    cells = [[i for i in range(m) if colors[i] == j] for j in range(len(set(colors)))]
    members = [[i for i in range(m) if L >> i & 1] for L in lines]
    best = None
    for chunks in product(*(permutations(cell) for cell in cells)):
        images = [0]*m
        for i,v in enumerate(v for chunk in chunks for v in chunk): images[v] = 1 << i
        cand = tuple(sorted(sum(images[i] for i in b) for b in members))
        if best is None or cand < best: best = cand
    return best

def extend(m, longs):
    lines = list(longs)
    for i,j in combinations(range(m),2):
        b = (1<<i)|(1<<j)
        if not any((L&b)==b for L in longs): lines.append(b)
    def disjoint(start, used, chosen):
        yield chosen
        for i in range(start,len(lines)):
            if not (used & lines[i]):
                yield from disjoint(i+1, used|lines[i], chosen+(lines[i],))
    for D in disjoint(0,0,()):
        yield canon(m+1,tuple(sorted([L for L in longs if L not in D]+[L|(1<<m) for L in D])))

simples=[{()}]
for m in range(8):
    simples.append({v for lines in simples[m] for v in extend(m,lines)})
print("simple rank <=3 isomorphism types by size:",[len(s) for s in simples],flush=True)

n=8; E=(1<<n)-1
def dual_gamma(m,lines,blocks):
    # blocks are the parallel classes of the low-rank matroid; unused elements are loops.
    def rk(s):
        v=sum(1<<j for j,b in enumerate(blocks) if s&b)
        if v.bit_count()<=2:return v.bit_count()
        return 2 if any((v&b)==v for b in lines) else 3
    k=rk(E); r=n-k
    R=[s.bit_count()+rk(E^s)-k for s in range(E+1)]
    flats=[s for s in range(E+1) if all(R[s | (1<<j)]>R[s] for j in range(n) if not s>>j&1)]
    F={}; H=[0]*r
    for t in flats:
        h=R[t]
        if h==0:F[t]=[1];continue
        f=[0]*(h+1)
        for s,g in F.items():
            if s&t!=s:continue
            d=h-R[s];sgn=(-1)**(d+1)
            for i,a in enumerate(g):
                for j in range(d+1):f[i+j]+=sgn*a
                if t==E:
                    for j in range(d):H[i+j]+=sgn*a
        F[t]=f
    assert H==H[::-1] and H[0]>0
    g=[]
    for j in range((r-1)//2+1):
        v=H[j];g.append(v)
        for i in range(r-2*j): H[i+j]-=v*comb(r-1-2*j,i)
    assert not any(H) and min(g)>=0
    return r,tuple(g)

counts=Counter();gs=defaultdict(set)
for m,lset in enumerate(simples):
    for lines in lset:
        for cuts in combinations(range(1,n+1),m):
            blocks=tuple((1<<b)-(1<<a) for a,b in zip((0,)+cuts,cuts))
            r,g=dual_gamma(m,lines,blocks)
            counts[r]+=1;gs[r].add(g)
z=sp.Symbol("z")
for r,polys in sorted(gs.items()):
    for g in polys:
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        assert p.count_roots(-sp.oo,0)==p.degree(),(r,g)
    print("rank",r,"presentations",counts[r],"distinct gamma polynomials",len(polys),"all roots certified")
```
