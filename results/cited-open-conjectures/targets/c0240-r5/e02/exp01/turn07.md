```python
from collections import Counter
from itertools import combinations
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

# Check whether the missing four arise from three or four DISTINCT partial
# rows. Together with turns 4 and 6 this exhausts B in Z/7 x Z/4, for the
# interpretation where the seven satellites are a horizontal shift coset.
L = 127
def rot(x, j):
    return ((x << j) | (x >> (7-j))) & L

aff = np.array([[sum(1 << ((u*i+v) % 7) for i in range(7) if a >> i & 1)
                 for a in range(128)] for u in range(1,7) for v in range(7)],
               dtype=np.uint8)
least = aff.min(axis=0)
pc = np.array([a.bit_count() for a in range(128)],dtype=np.uint8)
un = np.zeros((128,128),dtype=np.uint8)
for z in range(1,128):
    bit = z & -z
    un[:,z] = un[:,z-bit] | [rot(a,bit.bit_length()-1) for a in range(128)]
block = pc[un[:,None,:] | np.arange(128,dtype=np.uint8)[None,:,None]]
delta = np.array([[[ (rot(a,j) & ~b).bit_count() for j in range(7)]
                   for b in range(128)] for a in range(128)],dtype=np.uint8)
triples = sorted({min(rot(sum(1 << i for i in q),j) for j in range(7))
                  for q in combinations(range(7),3)})
assert len(triples) == 5
tri = pc[un[:,triples]] - pc[:,None]
scale = 1 << 28
pow64 = np.array([scale >> i for i in range(29)],dtype=np.int64)
pow32 = pow64.astype(np.int32)
idx = np.arange(128,dtype=np.uint8)
high = pc >= 3

def invert(sizes):
    w = pow32[sizes]
    for j in range(7):
        h = 1 << j
        v = w.reshape(len(w),-1,2*h)
        v[:,:,:h] -= v[:,:,h:]
    return w

def actual(ow,iw):
    O = np.flatnonzero(high & (ow>0))
    I = np.flatnonzero(iw)
    j,k = np.nonzero((O[:,None] & I[None,:]) == 0)
    profit = int(ow[O].sum())
    edges = (np.r_[np.full(len(O),256),O[j],128+I],
             np.r_[O,128+I[k],np.full(len(I),257)])
    cap = np.r_[ow[O],np.full(len(j),profit+1),iw[I]]
    g = coo_matrix((cap,edges),shape=(258,258)).tocsr()
    return profit-int(maximum_flow(g,256,257).flow_value)

def check(R,s,counters,hits):
    # If an addition is made, at minimum every inside class with no usable
    # satellite must be paid for. First upper-bound total eligible profit
    # by counting horizontal pairs or triples. All comparisons are integral.
    cross = sum(delta[R[:,i],R[:,(i+s)%4]] for i in range(4))
    horiz = sum(delta[x,x,1:4] for x in R.T)
    three = sum(tri[x] for x in R.T)
    ub3 = np.minimum(7*pow64[horiz].sum(axis=1),
                     21*pow64[three].sum(axis=1))
    # ub3 is in units of 3*scale times the pivot-star size. An identical
    # satellite can never witness an outside member, so omit it here.
    active = ub3 + 3*np.where(cross!=0,pow64[cross],0).sum(axis=1) > 3*scale
    R = R[active]
    counters[1] += len(R)
    if not len(R):
        return
    allw = invert(sum(block[x,0] for x in R.T))
    iw = invert(sum(block[R[:,i],R[:,(i+s)%4]] for i in range(4)))
    ow = allw-iw
    assert np.all(ow>=0) and np.all(iw>=0)
    star = pow32[sum(pc[x] for x in R.T)]
    assert np.array_equal(iw.sum(axis=1),star)
    U = np.bitwise_or.reduce(np.where((ow>0)&high,idx,0),axis=1)
    necessary = ow[:,high].sum(axis=1) > np.where((U[:,None]&idx)==0,iw,0).sum(axis=1)
    for k in np.flatnonzero(necessary):
        counters[2] += 1
        g = actual(ow[k],iw[k])
        if g:
            # Account for the sign change of s under vertical reflection.
            r = R[k]
            key = min((tuple(map(int,f[r[[(v+e*i)%4 for i in range(4)]]])), (e*s)%4)
                      for f in aff for v in range(4) for e in (-1,1))
            assert hits.get(key,g) == g
            hits[key] = g

# Check a known positive in this convention before running the new cases.
control = {}
check(np.array([[0,0,1,127]],dtype=np.uint8),1,[0,0,0],control)
assert list(control.values()) == [573440],control

hits = {}
counts = [0,0,0]
for a in sorted(set(map(int,least[1:127]))):
    allowed = np.flatnonzero((least>=a) | (idx==0)).astype(np.uint8)
    b,c,d = np.meshgrid(allowed,allowed,allowed,indexing='ij')
    b,c,d = (x.ravel() for x in (b,c,d))
    distinct = lambda x: (x!=a)&(x!=0)&(x!=127)
    use = (b<=d) & (distinct(b).astype(np.int8) +
                      (distinct(c)&(c!=b)) + (distinct(d)&(d!=b)&(d!=c)) >= 2)
    b,c,d = b[use],c[use],d[use]
    def pack(b,c,d):
        return (b.astype(np.int32)<<14) | (c.astype(np.int32)<<7) | d
    key = pack(b,c,d)
    use = np.ones(len(b),dtype=bool)
    for f in aff[aff[:,a]==a]:
        p,q,t = f[b],f[c],f[d]
        use &= key <= pack(np.minimum(p,t),q,np.maximum(p,t))
    R = np.column_stack((np.full(use.sum(),a,dtype=np.uint8),b[use],c[use],d[use]))
    sub = [len(R)*4,0,0]
    for i in range(0,len(R),1024):
        for s in range(4):
            check(R[i:i+1024],s,sub,hits)
    counts = [x+y for x,y in zip(counts,sub)]
    print("anchor",a,"placements / passed overlap bound / required cut",sub,
          "positive canonical placements so far",len(hits),flush=True)
print("totals (anchoring may repeat orbits)",counts)
print("additional positive targets",len({r for r,s in hits}))
for (r,s),g in sorted(hits.items(),key=lambda x:-x[1]):
    print("B",r,"offset",s,"gain",g)
```
