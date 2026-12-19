```python
from itertools import product
from time import monotonic
import numpy as np

start = monotonic()
OR = np.bitwise_or.reduce
one = np.uint64(1)

def matrices(q, admissible):
    lo = int(admissible)
    return [(a,b,c,d) for a,b,c,d in product(range(lo,q), repeat=4)
            if (a*d-b*c)%2 and (a,c)<(b,d)
            and (not admissible or ((a+b)%q and (c+d)%q))]

def xy(q, Ds):
    a,b,c,d = np.asarray(Ds,dtype=np.int64).T[:,:,None,None]
    h = np.array([pow(a*d-b*c,-1,q) for a,b,c,d in Ds])[:,None,None]
    s = np.arange(q)[None,:,None]
    t = np.arange(q)[None,None,:]
    return h*(-d*s-b*t)%q, h*(c*s+a*t)%q

# q=16: normalized two-link prefixes. Each P[t] is the exact
# degree support from 0 to t; two links have maximum degree 62.
q = 16
Ds = matrices(q,True)
s = np.arange(q,dtype=np.int64)
ends = [[s+b*s%q, (s-1)%q+(b*s-1)%q+1] for b in range(2,q)]
blocks = []
for i in range(0,len(Ds),128):
    x,y = xy(q,Ds[i:i+128])
    Z = (one<<(x+y).astype('uint64')) | (one<<(((x-1)%q+(y-1)%q+1).astype('uint64')))
    for j,k in ends:
        blocks.append(OR((Z<<j.astype('uint64')[None,:,None]) |
                         (Z<<k.astype('uint64')[None,:,None]),axis=1))
P = np.unique(np.concatenate(blocks),axis=0)
del blocks
n = len(P)
print("q16 prefix profiles",n,"ordered prefix/suffix pairs",n*n,flush=True)
ix = {}
for t in range(q):
    for d in range(63):
        b = np.packbits(((P[:,t]>>np.uint64(d))&one).astype('uint8'),bitorder='little')
        ix[t,d] = int.from_bytes(b.tobytes(),'little')
rows = P.tolist()
full = (1<<n)-1

def missing(targets):
    # i-th suffix bit set iff at least one join carry realizes a target.
    # A reversed link negates and swaps the rows, preserving admissibility.
    opts = []
    for t in range(q):
        for d in range(63):
            z = 0
            for L in targets:
                z |= ix.get((t,L-d),0)
            if z:
                opts.append((z.bit_count(),t,1<<d,z))
    opts.sort(key=lambda e:-e[0])
    count = 0
    for p in rows:
        hit = 0
        for _,t,b,z in opts:
            if p[t]&b:
                hit |= z
                if hit==full: break
        count += n-hit.bit_count() if hit!=full else 0
    print("q16 four links missing every degree in",targets,":",count,"of",n*n,flush=True)
    return count

m64 = missing([64])
m80 = missing([80])
m5 = missing([49,80]) if m80 else 0
print("q16 arbitrary rank 5 certified by four links plus empty/full fifth:",m5==0,
      "; arbitrary rank 4 at degree 64:",m64==0,"seconds",round(monotonic()-start,1),flush=True)
del P, rows, ix

# An independent certificate for infinitely many lifts, within the same
# transfer test. Omit marks, and work even with matrices having zeros
# after reduction. A degree rq witness mod q lifts to degree rQ at
# every dyadic Q divisible by q by scaling all multiplicities by Q/q.
# A 4-link ABAB loop of degree 4q at a seed's initial carry pads that
# seed by four links. Seeds ABABC and ABABABC cover all odd ranks >=5.
def unmarked(q,Ds):
    x,y = xy(q,Ds)
    return (x+y).astype('uint64')

def append(P,J):
    return OR(P[:,:,:,None]<<J[:,None,:,:],axis=2)

def failed(q,A,B,C):
    # B and C are batches. uint64 truncation is exact for all queried
    # degrees: we only shift left, and the maximum target is 7*8=56.
    two = append((one<<A)[None,:,:],B)
    four = append(append(two,A[None,:,:]),B)
    six = append(append(four,A[None,:,:]),B)
    pad = ((four.diagonal(axis1=1,axis2=2)>>np.uint64(4*q))&one).astype(bool)
    def seed(P,r):
        shifts = np.uint64(r*q)-C.transpose(0,2,1)
        hits = ((P[:,None,:,:]>>shifts[None,:,:,:])&one).astype(bool)
        return np.any(hits & pad[:,None,:,None],axis=(2,3))
    return ~(seed(four,5) & seed(six,7))

D4 = matrices(4,False)
J4 = unmarked(4,D4)
bad4 = {}
for a,A in enumerate(J4):
    mask = failed(4,A,J4,J4)
    for b in np.where(np.any(mask,axis=1))[0]:
        bad4[a,int(b)] = np.flatnonzero(mask[b])
n4 = sum(map(len,bad4.values()))
print("mod4 unrestricted ordered triples",len(D4)**3,"all-rank lift certificates",
      len(D4)**3-n4,"uncertified",n4,"exceptional ordered A,B",len(bad4),flush=True)

D8 = matrices(8,False)
J8 = unmarked(8,D8)
idx4 = {D:i for i,D in enumerate(D4)}
lifts = [[] for _ in D4]
for i,(a,b,c,d) in enumerate(D8):
    (a,c),(b,d) = sorted(((a%4,c%4),(b%4,d%4)))
    lifts[idx4[a,b,c,d]].append(i)
assert all(len(u)==16 for u in lifts)
inherited = (len(D4)**3-n4)*16**3
checked = misses = 0
first = None
for (a,b),cs in bad4.items():
    bi = lifts[b]
    ci = [i for c in cs for i in lifts[c]]
    B,C = J8[bi],J8[ci]
    for ai in lifts[a]:
        mask = failed(8,J8[ai],B,C)
        checked += mask.size
        misses += int(mask.sum())
        if first is None and np.any(mask):
            u,v = np.argwhere(mask)[0]
            first = (D8[ai],D8[bi[u]],D8[ci[v]])
    if monotonic()-start>200: break
print("mod8 unrestricted ordered triples",len(D8)**3,"inherited",inherited,
      "newly tested",checked,"new certificates",checked-misses,"tested but uncertified",misses,
      "untested",len(D8)**3-inherited-checked,"first uncertified (not a counterexample)",first,
      "seconds",round(monotonic()-start,1),flush=True)
```
