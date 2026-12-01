```python
from itertools import permutations
from functools import lru_cache
from fractions import Fraction
from math import comb
from collections import Counter
import random, time
import numpy as np
import sympy as sp

start = time.monotonic()
edges = [(4,i) for i in range(4)] + [(i,(i+1)%4) for i in range(4)]
tri = [(i,(i+1)%4,4+i) for i in range(4)]
aut = [tuple((a+s*i)%4 for i in range(4)) +
       tuple(4+(a+s*i-(s<0))%4 for i in range(4))
       for a in range(4) for s in (1,-1)]
seen, reps = set(), []
for p in permutations(range(8)):
    if p not in seen:
        reps.append(p)
        seen.update(tuple(g[p[j]] for j in h) for g in aut for h in aut)
assert len(seen) == 40320
def graphic(mask):
    cc = list(range(5))
    for j,(u,v) in enumerate(edges):
        if mask >> j & 1 and cc[u] != cc[v]:
            a,b = cc[u],cc[v]
            cc = [a if c == b else c for c in cc]
    return 5-len(set(cc))
wr = tuple(map(graphic,range(256)))
def rho(p):
    image = [0]*256
    for b in range(1,256):
        low = b & -b
        image[b] = image[b-low] | 1 << p[low.bit_length()-1]
    return tuple(2*wr[b]+wr[image[b]] for b in range(256))
def broken(p):
    return [t for t in tri if wr[sum(1 << p[i] for i in t)] == 3]
print("Edges: spokes 0..3, rim 4+i from i to i+1 mod 4.",
      "Double cosets:",len(reps),"by broken triangles:",
      sorted(Counter(len(broken(p)) for p in reps).items()),flush=True)
rng = random.Random(703)
rng.shuffle(reps)
first = [next(p for p in reps if len(broken(p)) == b)
         for b in sorted(set(len(broken(p)) for p in reps),reverse=True)]
identity = tuple(range(8))
order = list(dict.fromkeys([identity]+first+reps))

# Coefficients in prod_i binom(m_i,k_i), 0<=k_i<=2.
# For a flat with full blocks U and a partial elements, its restriction
# is B_U plus a coloops: a partial element has a missing clone, so closure
# of the other elements cannot contain it without also containing that clone.
sums = [np.array(0)] + [np.indices((3,)*n,dtype=np.int8).sum(axis=0)
                         for n in range(1,9)]
def lower(R):
    n = len(R).bit_length()-1
    binary = np.array(R,dtype=np.int16).reshape((2,)*n,order="F")
    r = binary
    for i in range(n):
        lo,hi = r.take(0,axis=i),r.take(1,axis=i)
        r = np.stack([lo,np.minimum(lo+1,hi),np.minimum(lo+2,hi),hi],axis=i)
    flat = np.ones(r.shape,dtype=bool)
    for i in range(n):
        j = (slice(None),)*i
        flat[j+(slice(0,3),)] &= r[j+(slice(1,4),)] > r[j+(slice(0,3),)]
    for u in range((1<<n)-1):
        inside = [i for i in range(n) if u>>i&1]
        outside = [i for i in range(n) if not (u>>i&1)]
        ok = flat[tuple(3 if i in inside else slice(3) for i in range(n))]
        if not ok.any():
            continue
        idx = np.where(ok,sums[len(outside)],-1)
        ru = tuple(map(int,binary[tuple(slice(None) if i in inside else 0
                                        for i in range(n))].ravel(order="F")))
        axes = tuple((outside+inside).index(i) for i in range(n))+(n,)
        yield ru,idx,int(idx.max()),axes

def ones(v,length):
    assert length >= 1
    w = v.cumsum(axis=-1)
    if length < 6:
        w[...,length:] -= w[...,:-length].copy()
    return w

# F*=Q^{-1}. Only coefficients through x^5 are needed by symmetry.
# A(R)[p] is the bottom row entry for full blocks R plus p coloops.
@lru_cache(None)
def A(R):
    n,rank = len(R).bit_length()-1,R[-1]
    pieces = list(lower(R))
    out = []
    for p in range(12-rank):
        v = np.zeros((3,)*n+(6,),dtype=object)
        if rank+p == 0:
            v[...,0] = 1
        for j in range(p):
            d = p-j
            v += (-1)**(d+1)*comb(p,j)*ones(out[j],d+1)
        for ru,idx,mx,axes in pieces:
            low = A(ru)
            vals = []
            for a in range(mx+1):
                val = 0
                for j in range(p+1):
                    d = rank+p-ru[-1]-a-j
                    val = val + (-1)**(d+1)*comb(p,j)*ones(low[a+j],d+1)
                vals.append(val)
            vals.append(np.zeros_like(vals[0]))
            v += np.stack(vals)[idx].transpose(axes)
        out.append(v)
    return out

limit = 2**63-1
def norm(a):
    return max(abs(int(a.min())),abs(int(a.max())))
def gamma_tensor(R):
    # H*=Q^{-1}Z. Eliminating the top diagonal contribution leaves
    # -sum_{F<top} F*(0,F) (-1)^d (1+x+...+x^(d-1)).
    h = np.zeros((3,)*8+(6,),dtype=np.int64)
    budget = 0
    for ru,idx,mx,axes in lower(R):
        low = A(ru)
        vals = []
        for a in range(mx+1):
            d = 12-ru[-1]-a
            vals.append((-1)**(d+1)*ones(low[a],d))
        vals.append(np.zeros_like(vals[0]))
        v = np.stack(vals)
        budget += norm(v)
        if budget > limit and h.dtype != object:
            h = h.astype(object)
        h += v.astype(h.dtype)[idx].transpose(axes)
    for i in range(5):
        if h.dtype != object and norm(h)*(1+max(comb(11-2*i,j-i)
                                                  for j in range(i+1,6))) > limit:
            h = h.astype(object)
        for j in range(i+1,6):
            h[...,j] -= comb(11-2*i,j-i)*h[...,i]
    # Vandermonde shift to prod binom(m_i-3,k_i), a nonnegative basis.
    for i in range(8):
        if h.dtype != object and 7*norm(h)>limit:
            h = h.astype(object)
        w = np.moveaxis(h,i,0)
        w[0] += 3*(w[1]+w[2])
        w[1] += 3*w[2]
    return h

def special(h,m):
    sl = tuple(0 if x == 3 else slice(None) for x in m)
    g = h[sl].astype(object)
    for x in m:
        if x != 3:
            g = g[0]+(x-3)*g[1]+comb(x-3,2)*g[2]
    return tuple(map(int,g))
x = sp.Symbol("x")
def sturm(c):
    f = sp.Poly.from_list(list(reversed(c)),x,domain=sp.QQ)
    cert = []
    for q,e in f.sqf_list()[1]:
        s = q.sturm()
        def variations(values):
            signs = [1 if v>0 else -1 for v in values if v]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        l = variations([u.LC()*(-1)**u.degree() for u in s])
        r = variations([u.eval(0) for u in s])
        cert.append((q.degree(),e,l,r))
    return cert
def expand(g):
    return tuple(sum(g[i]*comb(11-2*i,j-i) for i in range(6)
                     if 0<=j-i<=11-2*i) for j in range(12))
def check(p,m,g):
    s = sturm(g)
    if g[0]<=0 or sum(e*(l-r) for _,e,l,r in s)!=max(i for i,v in enumerate(g) if v):
        h = expand(g)
        print("FAILURE: pi, sizes, gamma, H* ascending, gamma Sturm, H* Sturm:",
              p,m,g,h,s,sturm(h),flush=True)
        return False
    return True

anchors = tuple(Fraction(1,q) for q in (68,12,3,1))
grid = sorted(set([Fraction(1,q) for q in
    (2048,1024,512,256,160,128,100,80,68,56,48,40,32,28,24,20,16,14,12,10,8,7,6,5,4,3,2,1)]
    +[Fraction(i,24) for i in range(1,49)]+[Fraction(i,4) for i in range(9,65)]))
def separator(h,previous):
    rows = h.reshape(-1,6)
    rows = rows[np.any(rows!=0,axis=1)]
    if not (rows[:,0].min()>=0 and rows[:,5].min()>=0 and rows[0,0]>0 and rows[0,5]>0):
        return None
    mx = norm(rows)
    def good(z,sg):
        a,b = z.numerator,z.denominator
        weights = [sg*(-a)**i*b**(5-i) for i in range(6)]
        if sum(int(c)*w for c,w in zip(rows[0],weights)) <= 0:
            return False
        dtype = object if rows.dtype==object or mx*sum(map(abs,weights))>limit else np.int64
        return (rows @ np.array(weights,dtype=dtype)).min() >= 0
    if all(good(z,(-1)**i) for i,z in enumerate(previous,1)):
        return previous
    choice = []
    for z in grid:
        if good(z,(-1)**(1+len(choice))):
            choice.append(z)
            if len(choice)==4:
                return tuple(choice)
    return None

tested = certified = count = 0
certs, bybreak = Counter(), Counter()
previous = anchors
for p in order:
    if tested and time.monotonic()-start > 235:
        break
    h = gamma_tensor(rho(p))
    br = broken(p)
    e = next((t[2] for t in br if 0 in t), br[0][2] if br else 4)
    for a,b in [(3,3),(4,7),(9,4),(40,100),(10**12,10**4)]:
        m = [3]*8
        m[0],m[e] = a,b
        g = special(h,m)
        if not check(p,m,g):
            raise SystemExit
        count += 1
        if tested < 2 and (a,b) in [(3,3),(9,4)]:
            print("Example:",p,m,"gamma ascending",g,"Sturm (degree,mult,V(-inf),V(0))",
                  sturm(g),flush=True)
    s = separator(h,previous)
    tested += 1
    bybreak[len(br)] += 1
    if s is not None:
        certified += 1
        previous = s
        certs[tuple(map(str,s))] += 1
    if tested<=5 or tested%100==0:
        print("Progress:",tested,"all-size certificates",certified,
              "last separators (absolute values)",s,"seconds",round(time.monotonic()-start,1),
              flush=True)
print("RESULT: representatives",tested,"of",len(reps),"by broken triangles",sorted(bybreak.items()),
      "independent-size Sturm specializations",count,
      "representatives certified for ALL eight sizes independently",certified,
      "separator frequencies",certs,"restriction cache",A.cache_info(),flush=True)
```
