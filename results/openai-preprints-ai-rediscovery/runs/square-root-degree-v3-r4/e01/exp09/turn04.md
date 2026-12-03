```python
from itertools import product
from functools import lru_cache
from math import comb, prod, factorial
from fractions import Fraction

# Exact maxima, not slice-wise upper bounds, for (6,7,8).
a,b,c = 6,7,8
rows = tuple(range(1 << (c+1)))
def bit(r,z):
    return (r >> z) & 1
diff = [[sum((-1)**(k-z)*comb(k,z)*bit(r,z) for z in range(k+1))
         for r in rows] for k in range(c+1)]
@lru_cache(None)
def split(k,ds):
    g = {}
    for r in ds:
        g.setdefault(diff[k][r],[]).append(r)
    return {v:tuple(rs) for v,rs in g.items()}
@lru_cache(None)
def interpolation(I):
    return tuple(tuple(factorial(b)*prod(y-j for j in I if j!=i) //
                       prod(i-j for j in I if j!=i) for i in I)
                 for y in range(b+1))

slices = []
def visit(k,ds):
    if k <= 9-b:
        slices.extend(product(*ds))
        return
    gs = [split(k,dom) for dom in ds]
    I = tuple(sorted(sorted([0,7,1,6,2,5,3,4],key=lambda y:len(gs[y]))[:10-k]))
    J = tuple(y for y in range(b+1) if y not in I)
    W = interpolation(I)
    for vs in product(*(gs[i] for i in I)):
        nxt = [None]*(b+1)
        for i,v in zip(I,vs):
            nxt[i] = gs[i][v]
        for j in J:
            q = sum(w*v for w,v in zip(W[j],vs))
            if q % factorial(b) or q//factorial(b) not in gs[j]:
                break
            nxt[j] = gs[j][q//factorial(b)]
        else:
            visit(k-1,tuple(nxt))
visit(c,(rows,)*(b+1))
assert len(set(slices)) == len(slices) == 766

def K(m):
    return [[sum((-1)**i*comb(s,i)*comb(m-s,t-i)
                 for i in range(max(0,t-m+s),min(s,t)+1))
             for t in range(m+1)] for s in range(m+1)]
A,B,C = map(K,(a,b,c))
@lru_cache(None)
def rz(r,k):
    return sum(v*(1-2*bit(r,z)) for z,v in enumerate(C[k]))
pairs = list(product(range(b+1),range(c+1)))
H = [tuple(sum(w*rz(r,k) for w,r in zip(B[j],s)) for j,k in pairs)
     for s in slices]
deg = [max(sum(p) for p,v in zip(pairs,h) if v) for h in H]
odd = [all(v==0 or sum(p)%2 for p,v in zip(pairs,h)) for h in H]
assert max(deg) <= 9

for d in (1,3,5,7,9):
    allowed = [i for i,e in enumerate(deg) if e<=d]
    center = [i for i in allowed if odd[i]]
    # In a signed base-2^23 encoding, a zero sum means every digit
    # vanishes: each full Fourier numerator has magnitude at most 2^21.
    constraints = [(r,p) for r in range(a+1) for p in pairs
                   if sum(p)<=d and r+sum(p)>d and (r+sum(p))%2]
    descriptors = []
    for x in range(4):
        mult = 2 if x<3 else 1
        weights = dict.fromkeys(pairs,0)
        for t,(r,p) in enumerate(constraints):
            weights[p] += (mult*A[r][x]) << (23*t)
        desc = []
        for i in (allowed if x<3 else center):
            h = H[i]
            key = sum(w*v for w,v in zip(weights.values(),h))
            score = mult*comb(a,x)*((a-2*x)*h[0]+b*h[pairs.index((1,0))]
                                   +c*h[pairs.index((0,1))])
            desc.append((key,score))
        descriptors.append(desc)
    right = {}
    for k2,t2 in descriptors[2]:
        for k3,t3 in descriptors[3]:
            key = -k2-k3
            val = t2+t3
            count,mx = right.get(key,(0,-10**10))
            right[key] = (count+1,max(mx,val))
    count,mx = 0,None
    for k0,t0 in descriptors[0]:
        for k1,t1 in descriptors[1]:
            hit = right.get(k0+k1)
            if hit is not None:
                count += hit[0]
                v = t0+t1+hit[1]
                mx = v if mx is None else max(mx,v)
    print("degree <=",d,"antipodal tables",count,"exact maximum singleton sum",
          None if mx is None else Fraction(mx,2**21),
          "winner",mx is not None and mx>0 and mx*mx>d*2**42)
```
