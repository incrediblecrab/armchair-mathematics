```python
from functools import cache
from itertools import product
from math import comb, prod
from fractions import Fraction
import numpy as np
import sympy as sp

seed = ((0,2),(2,4),(0,4),(4,6),(0,6),(6,8))
factors = ((1,3),(3,5),(5,7),(1,7),(3,7),(1,8))
zero = (0,)*6
unit = [tuple(int(i == j) for i in range(6)) for j in range(6)]

# Independent Laurent expansions, dividing only by initial diagonals.
@cache
def pt(i,j):
    if i > j:
        return pt(j,i)
    if j == i+1 or (i,j) == (0,8):
        return {zero:1}
    if (i,j) in seed:
        return {unit[seed.index((i,j))]:1}
    a,b = next((a,b) for a,b in seed if i<a<j<b or a<i<b<j)
    d = unit[seed.index((a,b))]
    out = {}
    for c,e in ((a,b),(b,a)):
        for p,m in pt(i,c).items():
            for q,n in pt(j,e).items():
                r = tuple(x+y-z for x,y,z in zip(p,q,d))
                out[r] = out.get(r,0) + m*n
    return out

B = sp.zeros(6)
for sides in ((0,1,2),(2,3,4),(4,5,None)):
    for i,j in zip(sides,sides[1:]+sides[:1]):
        if i is not None and j is not None:
            B[i,j] += 1
            B[j,i] -= 1
step = (-1,0,0,1,0,1)
assert tuple(B*sp.Matrix(step)) == unit[1]
Bi = B.inv()
paths = ((0,1),(1,2,3),(3,4,5),(0,2,4,5),(1,2,4,5),(0,2,4))
bases, single = [], []
for f,path in zip(factors,paths):
    raw = pt(*f)
    heights = {tuple(Bi*sp.Matrix(p)):c for p,c in raw.items()}
    low = tuple(min(h[j] for h in heights) for j in range(6))
    H = {tuple(int(a-b) for a,b in zip(h,low)):c for h,c in heights.items()}
    ideals = {}
    for bits in product(range(2),repeat=len(path)):
        h = tuple(dict(zip(path,bits)).get(j,0) for j in range(6))
        if all(h[i]>=h[j] for i in path for j in path if B[i,j]==1):
            ideals[h] = 1
    assert H == ideals, (f,H,ideals)
    single.append(H)
    bases.append(tuple(int(x) for x in B*sp.Matrix(low)))
print("Ptolemy checked; term counts and Laurent bases:", list(zip(map(len,single),bases)), flush=True)

def shift_slices(s):
    return (tuple(slice(k,None) for k in s),
            tuple(slice(None,-k or None) for k in s))

def times(P, steps, n):
    for _ in range(n):
        Q = P.copy()
        for s in steps:
            dst,src = shift_slices(s)
            Q[dst] += P[src]
        P = Q
    return P

def shifted(P,s):
    Q = np.zeros_like(P)
    dst,src = shift_slices(s)
    Q[dst] = P[src]
    return Q

def independent_check(m,center):
    # Extract the three targets by a separate product DP on Ptolemy monomials.
    # B^{-1} is used only to prune Laurent exponents outside suffix bounds.
    ids = sorted((i for i,n in enumerate(m) for _ in range(n)),
                 key=lambda i:-len(single[i]))
    suffix = [zero]*(len(ids)+1)
    for k in reversed(range(len(ids))):
        suffix[k] = tuple(t+int(j in paths[ids[k]]) for j,t in enumerate(suffix[k+1]))
    @cache
    def coeff(k,h):
        if any(t<0 or t>s for t,s in zip(h,suffix[k])):
            return 0
        if k == len(ids):
            return 1
        return sum(c*coeff(k+1,tuple(t-v for t,v in zip(h,p)))
                   for p,c in single[ids[k]].items())
    return tuple(coeff(0,tuple(t+d*v for t,v in zip(center,step))) for d in (-1,0,1))

def search(m):
    A,b,C,D,E,F = m
    X,Y,Z,U,V,W = (sum(n for n,path in zip(m,paths) if j in path) for j in range(6))
    bound = prod(len(H)**n for H,n in zip(single,m))
    dtype = np.int64 if bound < 2**63 else object
    LP = np.zeros((X+1,Y+1),dtype=dtype)
    RP = np.zeros((U+1,V+1,W+1),dtype=dtype)
    LP[0,0] = RP[0,0,0] = 1
    LP = times(LP,[(1,0),(1,1)],A)
    RP = times(RP,[(1,0,0),(1,1,0),(1,1,1)],C)

    @cache
    def left(mark_b,mark_a):
        P = times(LP,[(0,1)],b+E-mark_b)
        P = times(P,[(1,0)],mark_a)
        return shifted(P,(0,mark_b))

    @cache
    def right(k,p,t):
        P = times(RP,[(1,0,0)],k)
        P = times(P,[(0,0,1)],p)
        P = times(P,[(0,1,0),(0,1,1)],D+E-p)
        P = times(P,[(0,1,0)],F-t)
        return shifted(P,(0,p+t,0))

    powers = (b,D,E,F)
    groups = [[] for _ in range(Z+1)]
    for s in product(*(range(n+1) for n in powers)):
        groups[sum(s)].append((s,prod(comb(n,k) for n,k in zip(powers,s))))
    best = [None,None]
    checked = switched = 0
    base = sp.Matrix([sum(n*p[j] for n,p in zip(m,bases)) for j in range(6)])
    for z,group in enumerate(groups):
        shape = LP.shape+RP.shape
        T = np.zeros(shape,dtype=dtype)
        peak = np.zeros_like(T)
        winner = np.full(shape,-1,dtype=np.int32)
        for label,((k,i,j,t),weight) in enumerate(group):
            L = left(k+j,i+t)
            R = right(k,i+j,t)
            term = (weight*L)[:,:,None,None,None]*R
            T += term
            better = term>peak
            winner[term==peak] = -1
            winner[better] = label
            np.maximum(peak,term,out=peak)
        sl = (slice(2,None),slice(None),slice(None,-2),slice(None),slice(None,-2))
        sm = (slice(1,-1),slice(None),slice(1,-1),slice(None),slice(1,-1))
        sr = (slice(None,-2),slice(None),slice(2,None),slice(None),slice(2,None))
        l,mid,r = T[sl],T[sm],T[sr]
        valid = (l>0)&(r>0)
        wl,wr = winner[sl],winner[sr]
        swap = (wl>=0)&(wr>=0)&(wl!=wr)&(0<z<Z)
        indices = np.flatnonzero(valid)
        checked += len(indices)
        changed = swap[valid].tolist()
        switched += sum(changed)
        for ix,L,M,R,chg in zip(indices,l[valid].tolist(),mid[valid].tolist(),
                                  r[valid].tolist(),changed):
            num,den = M*M,L*R
            for cat in ((0,1) if chg else (0,)):
                old = best[cat]
                if old is not None and num*old[1]>=old[0]*den:
                    continue
                a,y,u,v,w = map(int,np.unravel_index(ix,mid.shape))
                h = (a+1,y,z,u+1,v,w+1)
                lc = tuple(map(int,base+B*sp.Matrix(h)))
                ends = tuple(group[int(wins.flat[ix])][0] if wins.flat[ix]>=0 else None
                             for wins in (wl,wr))
                best[cat] = (num,den,h,lc,(L,M,R),ends)
            if num < den:
                rec = best[0]
                assert independent_check(m,rec[2]) == rec[4]
                print("VERIFIED FAILURE (powers,height,Laurent center,triple,endpoint allocations):",
                      m,rec[2:],flush=True)
                return True
    def fmt(rec):
        return None if rec is None else (str(Fraction(rec[0],rec[1])),*rec[2:])
    print("powers",m,"positive-endpoint triples",checked,"unique endpoint switches",switched,
          "\n  global minimum",fmt(best[0]),"\n  switched interior minimum",fmt(best[1]),flush=True)
    left.cache_clear()
    right.cache_clear()
    return False

for m in ((1,2,2,3,1,2),(2,2,2,2,5,1),(2,2,2,6,2,2),
          (3,3,3,2,6,1),(1,3,2,9,2,2),(2,4,2,1,9,2),
          (2,1,4,3,7,3),(2,2,2,12,1,2),(1,1,1,1,16,1),(1,1,1,16,1,1)):
    if search(m):
        break
```
