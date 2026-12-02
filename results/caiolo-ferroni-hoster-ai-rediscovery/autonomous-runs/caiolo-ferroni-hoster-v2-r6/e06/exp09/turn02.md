```python
from itertools import product
from math import comb
from fractions import Fraction
import numpy as np

# Compute all 512 coefficients in the shifted size variables n_i-2 at once.
# Per coordinate: 0=empty, 1=singleton, 2=full/constant, 3=full/linear.
# A chain can choose a singleton in block i only once, so it is multi-affine.
S3, S4 = (3,)*9, (4,)*9
N = 4**9
typ = np.array([0], dtype=np.int32)
mask = np.array([0], dtype=np.int32)
for i in range(9):
    typ = (3*typ[:,None] + np.array([0,1,2,2], dtype=np.int32)).ravel()
    mask = (2*mask[:,None] + np.array([0,0,0,1], dtype=np.int32)).ravel()

def geometry(r, c, l):
    g = ([1,2,3,4,5,6,1,1,1 if c else 2] if r==9
         else [1,2,3,4,5,6,7,8,8 if c else 9])
    lines = {"123","456","157","247","168","348","269","359"}
    if l:
        lines.add("789")
    a = np.full(S3, 60, dtype=np.int16)
    for b in product((0,1), repeat=9):
        J = [i for i in range(9) if b[i]]
        rk = min(3,len(J)) - int("".join(str(i+1) for i in J) in lines)
        a[tuple(2*t for t in b)] = rk + len({g[i] for i in J})
    for i in range(9):
        z = np.moveaxis(a,i,0)
        lo, hi = z[0].copy(), z[2].copy()
        for t in range(3):
            z[t] = np.minimum(lo+t,hi)
    a = np.minimum(a,r)
    flat = np.ones(S3,dtype=bool)
    for i in range(9):
        f, z = np.moveaxis(flat,i,0), np.moveaxis(a,i,0)
        f[:-1] &= z[:-1] < z[1:]
    return [np.flatnonzero((flat & (a==h)).ravel()[typ]) for h in range(r+1)]

limit = 2**63-1
def mag(v):
    return max(abs(int(v.min())),abs(int(v.max())))

def zeta(A):
    v = A.reshape(S4+(A.shape[-1],))
    for i in range(9):
        assert mag(v) <= limit//4
        z = np.moveaxis(v,i,0)
        # When summing over subflats of a full block, singleton multiplicity
        # is n_i=2+(n_i-2), giving one term in each full-block channel.
        z[3] += z[1]
        z[2] += z[0] + 2*z[1]
        z[1] += z[0]
    return A

def coefficients(r,c,l):
    ix = geometry(r,c,l)
    Z = []
    for h in range(r+1):
        m = h - int(h==r)
        V = np.zeros((len(ix[h]),1+m//2),dtype=np.int64)
        if h==0:
            V[0,0] = 1
        for k in range(h):
            B = Z[k][ix[h]]
            d = h-k
            u = d-int(h==r)
            for j in range(1+u//2):
                w = (-1)**(d+1+j)*comb(u-j,j)
                block = V[:,j:j+B.shape[1]]
                assert mag(block) + abs(w)*mag(B) <= limit
                block += w*B
        if h==r:
            order = np.argsort(mask[ix[h]])
            assert np.array_equal(mask[ix[h]][order],np.arange(512))
            return V[order]
        A = np.zeros((N,V.shape[1]),dtype=np.int64)
        A[ix[h]] = V
        Z.append(zeta(A))

seed = {
    (9,0,0):(4103,1145375,18720071,41665916,7600123),
    (9,0,1):(4055,1128300,18416443,40953465,7464881),
    (9,1,0):(3031,852848,14040069,31458817,5773953),
    (9,1,1):(2807,787387,12953294,29013555,5324099),
    (10,0,0):(18148,11276155,329017833,1427925204,877575533),
    (10,0,1):(17908,11055523,321520905,1392253048,854141480),
    (10,1,0):(11353,6801454,195936511,844759932,517144940),
    (10,1,1):(10777,6387718,183341730,788676584,482003189)}
C = {}
for key in seed:
    A = coefficients(*key)
    assert tuple(A[0])==seed[key]
    C[key] = A
    print("r,c,l, nonzero size monomials:",key,np.count_nonzero(A.any(axis=1)),flush=True)

for r in (9,10):
    D = C[r,1,1]-C[r,1,0]-C[r,0,1]+C[r,0,0]
    print("mixed r, seed, min/max per gamma coefficient among 512 size monomials:",
          r,D[0].tolist(),D.min(axis=0).tolist(),D.max(axis=0).tolist())

ts = sorted({Fraction(a,2**b) for b in range(12) for a in (1,3,5,7,9,11,13,15)}
            | {Fraction(1,k) for k in range(1,65)})
def certify(keys):
    A = np.concatenate([C[k] for k in keys])
    seeds = [i*512 for i in range(len(keys))]
    print("constant/leading minima, all size monomials then seeds:",
          A.min(axis=0)[[0,4]].tolist(), A[seeds].min(axis=0)[[0,4]].tolist())
    # Native Python integers for scaled probe evaluations.
    rows = A.tolist()
    valid = {-1:{},1:{}}
    for t in ts:
        a,b = -t.numerator,t.denominator
        p,q,s,v,w = (a**j*b**(4-j) for j in range(5))
        vals = [p*i+q*j+s*k+v*l+w*m for i,j,k,l,m in rows]
        for sg in (-1,1):
            least = min(vals) if sg==1 else -max(vals)
            base = min(sg*vals[i] for i in seeds)
            if least>=0 and base>0:
                valid[sg][t] = (least,base)
    def cost(t):
        return (t.numerator+t.denominator, t.numerator, t.denominator)
    triples = []
    for mid in valid[1]:
        low = [t for t in valid[-1] if t<mid]
        high = [t for t in valid[-1] if t>mid]
        if low and high:
            triple = (min(low,key=cost),mid,min(high,key=cost))
            triples.append(triple)
    if not triples:
        print("No common certificate on probe grid.")
        return False
    triple = min(triples,key=lambda T:(sum(cost(t)[0] for t in T),tuple(cost(t) for t in T)))
    for t,sg in zip(triple,(-1,1,-1)):
        print("y, sign, minimum signed coefficient, minimum signed seed:",
              -t,sg,*valid[sg][t])
    return True

for keys in ([k for k in C if k[0]==9],[k for k in C if k[0]==10],list(C)):
    print("all nine sizes unbounded:",keys,flush=True)
    ok = certify(keys)
    if not ok and len(keys)==4:
        for key in keys:
            print("single geometry",key)
            certify([key])
```
