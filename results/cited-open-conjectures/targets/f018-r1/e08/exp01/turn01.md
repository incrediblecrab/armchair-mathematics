```python
from functools import cache
from itertools import permutations
from math import comb, gcd
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
seed = ((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
a,b,c,x,y,z = X = sp.symbols("a b c x y z")
initial = dict(zip(seed, X))

@cache
def p(i,j):
    if i > j:
        return p(j,i)
    if j-i in (1,8):
        return sp.Integer(1)
    if (i,j) in initial:
        return initial[i,j]
    for (v,w), den in initial.items():
        if i<v<j<w or v<i<w<j:
            return sp.cancel((p(i,v)*p(j,w) + p(i,w)*p(j,v))/den)
    raise ValueError((i,j))

u,t,s = c*y/a, b*x/c, a*z/b
P = 1+u+u*t
forms = (
    ((1,5),(1+a)*(1+u)+u*t),
    ((2,4),P+b),
    ((2,5),P),
    ((5,7),1+c+s*(1+u)),
    ((1,7),(1+c)*(1+a+t)+s*t),
    ((1,8),1+a+t+s*t),
)
shifts = []
for ij, form in forms:
    shift = sp.cancel(p(*ij)/form)
    exps = tuple(int(shift.as_powers_dict()[v]) for v in X)
    assert shift == sp.prod(v**e for v,e in zip(X,exps)), (ij,shift)
    shifts.append(exps)
print("Ptolemy shifts in seed order, for 15,24,25,57,17,18:", shifts, flush=True)

axes = "acust"  # load order (i,k,l,m,h)
terms = [("", "a", "u", "au", "ut"),
         ("", "c", "s", "su"),
         ("", "a", "t", "c", "ca", "ct", "st"),
         ("", "a", "t", "st"),
         ("", "u", "ut")]
terms = [[tuple(w.count(v) for v in axes) for w in ws] for ws in terms]
umax = int(np.iinfo(np.uint64).max)

def mul(f, ts):
    if f.dtype != object and int(f.max()) > umax//len(ts):
        f = f.astype(object)
    shape = tuple(n+max(off[j] for off in ts) for j,n in enumerate(f.shape))
    g = np.zeros(shape, dtype=f.dtype)
    for off in ts:
        g[tuple(slice(q,q+n) for q,n in zip(off,f.shape))] += f
    return g

def reduce_ratio(n,d):
    g = gcd(n,d)
    return (n//g,d//g)

best = {}
counts = [0]*5  # tables, joined triples, raw K0^2<LR, T=0, T>0
def search(powers, stop):
    W = np.ones((1,)*5, dtype=np.uint64)
    for exponent, factor in zip(powers, terms):
        for _ in range(exponent):
            W = mul(W, factor)
    prev, cur = W, mul(W, terms[-1])
    for r in range(1,stop+1):
        nxt = mul(cur, terms[-1])
        nl = prev.shape[2]
        L = prev[:, :-2, :, :, :]
        M = cur[:, 1:-1, :nl, :, 1:]
        R = nxt[:, 2:, :nl, :, 2:]
        assert L.shape == M.shape == R.shape
        mask = (L!=0) & (R!=0)
        size = int(mask.sum())
        counts[0] += 1
        counts[1] += size
        if size:
            bn, bd, idx = 0, 0, -1
            rawloss = equal = wins = 0
            for q,(v,w,yv) in enumerate(zip(L[mask].tolist(), M[mask].tolist(),
                                              R[mask].tolist())):
                n, d = w*w, v*yv
                rawloss += n<d
                gap = (r+1)*n-r*d
                equal += gap==0
                wins += gap<0
                if idx<0 or n*bd < bn*d:
                    bn, bd, idx = n,d,q
            counts[2] += rawloss
            counts[3] += equal
            counts[4] += wins
            n,d = reduce_ratio((r+1)*bn,r*bd)
            if r not in best or n*best[r][1] < best[r][0]*d or wins:
                pos = tuple(map(int,np.unravel_index(np.flatnonzero(mask)[idx],L.shape)))
                i,k0,l,m,h0 = pos
                load = i,k0+1,l,m,h0+1
                tri = tuple(int(arr[pos]) for arr in (L,M,R))
                best[r] = (n,d,powers,load,tri)
                if wins:
                    v,w,yv = tri
                    T = r*v*yv-(r+1)*w*w
                    j = (r+1)*w*w//T+1
                    B = r+j
                    i,k,l,m,h = load
                    A,D,E,F = powers
                    ee = (A,B,0,D,E,F)
                    normalized = (i-l+m,j-m+h,k+l-h,h,l,m)
                    center = tuple(q+sum(e*sh[k0] for e,sh in zip(ee,shifts))
                                   for k0,q in enumerate(normalized))
                    actual = tuple(comb(B,r+off)*val for off,val in zip((-1,0,1),tri))
                    assert actual[1]**2 < actual[0]*actual[2]
                    print("HIT: powers 15,24,25,57,17,18 =",ee,"seed =",seed,
                          "02-center =",center,"triple =",actual,"r,load,K =",r,load,tri,
                          flush=True)
                    return True
        prev, cur = cur, nxt
    return False

cases = [((1,6,4,2),16), ((2,4,7,1),16), ((4,2,5,3),16),
         ((1,8,2,3),18), ((3,2,8,1),18), ((1,5,5,1),22)]
cases += [(q,16) for q in permutations((1,2,3,4))]
cases += [((2,6,3,0),24), ((0,5,7,1),24), ((1,2,3,1),48)]
done = []
for powers, stop in cases:
    if monotonic()-start > 235:
        break
    hit = search(powers,stop)
    if hit:
        break
    done.append((powers,stop))
print("Completed (A,D,E,F), r=1..stop:",done)
print("tables, endpoint joins, raw losses, T=0, T>0:",counts)
for r in (1,2,4,8,12,16,18,22,24,32,48):
    if r in best:
        print("r, minimum ((r+1)M^2)/(rLR) as num,den; powers,load,K:",r,best[r])
```
