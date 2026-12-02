```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="cj73_", dir="."))
source = r'''
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, log2
import sympy as sp

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

@cache
def nested(n,l,p):
    # Nested rank-four primal with L inside P. Work on actual dual-flat
    # orbits: (i,j,k) counts elements of a cyclic subset in the three blocks.
    sizes = (l,p-l,n-p)
    states = sorted(product(*(range(v+1) for v in sizes)), key=sum)
    rank = {u:min(sum(u),2+u[1]+u[2],3+u[2],4) for u in states}
    def step(u,i,d):
        a = list(u); a[i] += d
        return tuple(a)
    flats = [u for u in states if all(rank[step(u,i,1)]>rank[u]
             for i in range(3) if u[i]<sizes[i])]
    lines = [u for u in flats if rank[u]==2]
    incid = Counter()
    for v in flats:
        if rank[v]!=3: continue
        mult = comb(sizes[0],v[0])*comb(sizes[1],v[1])*comb(sizes[2],v[2])
        for u in lines:
            if all(a<=b for a,b in zip(u,v)):
                incid[sum(u),sum(v)] += mult*comb(v[0],u[0])*comb(v[1],u[1])*comb(v[2],u[2])

    cyc = [u for u in states if all(rank[step(u,i,-1)]==rank[u]
           for i in range(3) if u[i])]
    # Integer packing is exact: an EL-chain is determined by its ordered
    # labels, so Theorem 4.9 bounds every H coefficient by n! * 2^n.
    B = 1 << (factorial(n).bit_length()+n+1)
    r = n-4
    V = [(-B)**d for d in range(r+1)]
    D = [(-1)**d*((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    done = []
    for u in cyc:
        i,j,k = u
        d = sum(u)-rank[u]
        sums = [0]*(d+1)
        for a,b,c,z,h in done:
            if a<=i and b<=j and c<=k:
                sums[d-z] += comb(i,a)*comb(j,b)*comb(k,c)*h
        h = V[d]-sum(x*y for x,y in zip(D,sums))
        done.append((i,j,k,d,h))
    assert done[-1][3]==r
    H = []
    for _ in range(r):
        h,c = divmod(h,B); H.append(c)
    assert h==0
    return gamma(H), incid

@cache
def weight(n,l,p):
    # Maximal primal flag size counts determine permutation rank-word
    # counts linearly; reverse/complement gives the dual rank words.
    # Thus Gamma is linear in these line-plane incidence counts.
    g,inc = nested(n,l,p)
    a = list(g)
    for (i,j),m in inc.items():
        if (i,j)==(l,p): continue
        assert i<=l and j<=p
        w = weight(n,i,j)
        for t in range(len(a)): a[t] -= m*w[t]
    return tuple(Q(v,inc[l,p]) for v in a)

def polynomial(n,lines,planes):
    inc = Counter((l.bit_count(),p.bit_count()) for p in planes for l in lines if l&p==l)
    a = [Q(0)]*((n-5)//2+1)
    for (l,p),m in inc.items():
        for i,v in enumerate(weight(n,l,p)): a[i] += m*v
    assert all(v.denominator==1 for v in a)
    return tuple(map(int,a))

def deletion(n,key):
    # A,B are noncollinear affine triangles in the two cover planes.
    # dA[i], dB[i] are the directions of the edges opposite vertex i.
    # Directions 0,...,5 can be realized by distinct rational slopes:
    # any three distinct slopes are the edge directions of a triangle.
    k,h,a,b = key
    s = n-6
    dA = (0,1,2)
    dB = tuple(range(k))+tuple(range(3,6-k))
    selected = list(range(h))+list(range(k,k+a))+list(range(3,3+b))
    assert len(selected)<=s
    selected += list(range(6,6+s-len(selected)))
    point = {d:1<<(6+i) for i,d in enumerate(selected)}
    R = sum(point.values())
    A,B = R|7,R|56
    planes = {A,B}
    def cosets(ds,d,offset):
        single = [1<<(offset+i) for i in range(3)]
        if d not in ds: return single
        x = single[ds.index(d)]
        return [x,sum(single)^x]
    for d in set(dA+dB)|set(selected):
        for u,v in product(cosets(dA,d,0),cosets(dB,d,3)):
            f = u|v|point.get(d,0)
            if f.bit_count()>=3: planes.add(f)
    full = (1<<n)-1
    lines = set()
    for i,j in combinations(range(n),2):
        pair = (1<<i)|(1<<j)
        f = full
        for p in planes:
            if p&pair==pair: f &= p
        lines.add(f)
    return lines,planes,(A,B),dA,dB,selected

@cache
def separators(n):
    g,_ = nested(n,2,3)
    t = sp.Symbol("t")
    f = sp.Poly.from_list(list(reversed(g)),t)
    intervals = f.intervals(eps=sp.Rational(1,2**70))
    assert len(intervals)==len(g)-1 and all(m==1 and b<0 for (a,b),m in intervals)
    cuts = [Q(0)]
    roots = [(Q(a),Q(b)) for (a,b),m in reversed(intervals)]
    for (lo,hi),(lo2,hi2) in zip(roots,roots[1:]):
        z = -Q(2)**round((log2(float(-(lo+hi)/2))+log2(float(-(lo2+hi2)/2)))/2)
        cuts.append(z if hi2<z<lo else (hi2+lo)/2)
    return tuple(cuts)+(None,)

def value(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    z = 0
    for v in reversed(g): z = z*t+v
    return z

def margins(n,g):
    base,_ = nested(n,2,3)
    return tuple(Q(value(g,t),value(base,t)) for t in separators(n))

def ranked(n):
    result = []
    for k in range(4):
        for h,a in product(range(k+1),range(4-k)):
            for b in range(a+1):
                if h+a+b>n-6: continue
                key = (k,h,a,b)
                lines,planes,*_ = deletion(n,key)
                g = polynomial(n,lines,planes)
                vals = margins(n,g)
                result.append((min(vals),key,vals.index(min(vals)),g))
    return sorted(result)
'''
(work/"crossjoin.py").write_text(source)
exec(compile(source, str(work/"crossjoin.py"), "exec"))
print("Workspace:", work, flush=True)
for n in (13,17,21):
    rows = ranked(n)
    print("Deletion size:",n,"realized profiles:",len(rows),
          "separators:",tuple(map(str,separators(n))),flush=True)
    for ratio,key,i,g in rows[:3]:
        print("  profile (shared directions, selected shared, selected A-only, selected B-only):",
              key,"minimum signed ratio:",str(ratio),"at index",i,"Gamma:",g,flush=True)
```
