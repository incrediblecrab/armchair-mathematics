```python
from itertools import product
from functools import lru_cache, reduce
from math import comb, prod, gcd, lcm, factorial
from fractions import Fraction
import numpy as np
import sympy as sp

# Check the actual degree budgets, including even degrees and tables that
# are not antipodal. For five triples, z[t] is half the signed layer-sum
# difference between layers t and 15-t.
n = 15
weights = [[] for _ in range(8)]
for u in product(range(4), repeat=5):
    if sum(u) <= 7:
        weights[sum(u)].append(prod(comb(3,k) for k in u))
K = np.array([[sum((-1)**i * comb(t,i) * comb(n-t,j-i)
                    for i in range(max(0,j+t-n),min(j,t)+1))
               for t in range(8)] for j in range(16)],dtype=np.int64)

def five_layers(anti):
    layers = []
    for ws in weights:
        bs = 1
        for w in ws:
            bs = (bs | (bs << (2*w))) if anti else (bs | (bs << w) | (bs << (2*w)))
        m = sum(ws)
        layers.append(np.array([s-m for s in range(2*m+1) if bs>>s&1],dtype=np.int64))
    return layers

def five_bound(layers,d):
    q = (d+1)//2
    high = sp.Matrix(K[list(range(2*q+1,16,2)),:].tolist())
    B = -high[:,q:].inv()*high[:,:q]
    den = lcm(*(int(x.q) for x in B))
    A = np.array([[int(den*x) for x in row] for row in B.tolist()],dtype=np.int64)
    assert max(map(abs,A.flat))*q*max(sum(ws) for ws in weights) < 2**60
    look = []
    for t in range(q,8):
        m = sum(weights[t])
        lut = np.zeros(2*m+1,dtype=bool)
        lut[layers[t]+m] = True
        look.append((lut,m))
    low = list(range(1,2*q,2))
    divs = np.array([2**(n-d)*reduce(gcd,weights[j]) for j in low])
    best, count = None, 0
    U = np.empty((len(layers[q-1]),q),dtype=np.int64)
    U[:,-1] = layers[q-1]
    for prefix in product(*layers[:q-1]):
        U[:,:-1] = prefix
        V = U @ A.T
        ok = (V % den == 0).all(axis=1)
        V //= den
        for i,(lut,m) in enumerate(look):
            h = V[:,i]+m
            ok &= (h>=0) & (h<=2*m) & lut[h.clip(0,2*m)]
        if ok.any():
            z = np.hstack((U[ok],V[ok]))
            h = z @ K[low].T
            h = h[(h % divs == 0).all(axis=1)]
            if len(h):
                count += len(h)
                v = int(h[:,0].max())
                best = v if best is None else max(best,v)
    return count, None if best is None else Fraction(best,2**(n-1))

for anti in (True,False):
    layers = five_layers(anti)
    for d in (range(1,8,2) if anti else range(1,8)):
        cnt,bound = five_bound(layers,d)
        print("five triples", "antipodal" if anti else "unrestricted",
              "d",d,"layer profiles",cnt,"upper bound",bound,
              "excludes",bound is None or bound**2<=d,flush=True)

# Turn 4 found exactly 766 (7,8)-slices of degree <=9. The 2^8+2^9-2
# univariate slices already exhaust them. A nonconstant univariate Boolean
# slice on either block has degree >=6: a zero sixth difference on seven
# consecutive signs forces all seven equal (check below).
assert all(sum((-1)**i*comb(6,i)*(r>>i&1) for i in range(7)) != 0
           for r in range(1,127))
# If any (7,8)-slice depends on block 7, choose a nonzero Fourier coefficient
# of order j>=6 there. Across the 7 weights of block 6 this coefficient
# is a polynomial of degree <=9-j<=3, hence nonzero at >=4 weights.
# Dependence on block 8 would similarly need >=4 *disjoint* weights.
# Thus every full table uses only blocks (6,7) or only (6,8).
def pair_stats(b,c):
    rows = tuple(range(1<<(c+1)))
    diff = [[sum((-1)**(k-z)*comb(k,z)*(r>>z&1) for z in range(k+1))
             for r in rows] for k in range(c+1)]
    F = factorial(b)
    @lru_cache(None)
    def split(k,ds):
        g = {}
        for r in ds:
            g.setdefault(diff[k][r],[]).append(r)
        return {v:tuple(rs) for v,rs in g.items()}
    @lru_cache(None)
    def interp(I):
        return tuple(tuple(F*prod(y-j for j in I if j!=i) //
                           prod(i-j for j in I if j!=i) for i in I)
                     for y in range(b+1))
    score = [[comb(b,x)*sum(comb(c,z)*(1-2*(r>>z&1))*(b+c-2*x-2*z)
                            for z in range(c+1)) for r in rows] for x in range(b+1)]
    @lru_cache(None)
    def rowbest(x,ds):
        return max(score[x][r] for r in ds)
    ans = {}
    for d in range(6,10):
        count,best = 0,0
        def visit(k,ds):
            nonlocal count,best
            if k<=d-b:
                count += prod(map(len,ds))
                best = max(best,sum(rowbest(x,S) for x,S in enumerate(ds)))
                return
            gs = [split(k,S) for S in ds]
            order = sorted(range(b+1),key=lambda x:(len(gs[x]),min(x,b-x),x))
            I = tuple(sorted(order[:d-k+1]))
            J = [x for x in range(b+1) if x not in I]
            W = interp(I)
            for vs in product(*(gs[x] for x in I)):
                nxt = [None]*(b+1)
                for x,v in zip(I,vs):
                    nxt[x] = gs[x][v]
                for x in J:
                    a = sum(w*v for w,v in zip(W[x],vs))
                    if a % F or a//F not in gs[x]:
                        break
                    nxt[x] = gs[x][a//F]
                else:
                    visit(k-1,tuple(nxt))
        S = tuple(r for r in rows if all(diff[k][r]==0 for k in range(d+1,c+1)))
        visit(min(d,c),(S,)*(b+1))
        ans[d] = count,Fraction(best,2**(b+c))
    return ans

p,q = pair_stats(6,7),pair_stats(6,8)
for d in p:
    # Their intersection is the 128 Boolean functions of the size-6 block.
    count = p[d][0]+q[d][0]-128
    mx = max(p[d][1],q[d][1])
    print("(6,7,8) unrestricted d",d,"exact count",count,"exact max",mx,
          "excludes",mx**2<=d)
```
