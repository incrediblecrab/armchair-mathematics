```python
from itertools import combinations
from math import comb
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

# Vertical reflection was quotienting out four targets. Without identifying
# the two orientations, the ten positive geometric types have fourteen lifts.
# Use CRT coordinates (x mod 7,y mod 4), with the unique partial B-row at y=0.
L, U = 127, (1 << 28)-1
def rot(x,j):
    return ((x << j) | (x >> (7-j))) & L

def translates(r):
    return [sum(rot(r[(y-s)%4],j) << (7*y) for y in range(4))
            for s in range(4) for j in range(7)]

def old_gains(tr):
    ans = []
    for s in range(4):
        req = tr[7*s:7*s+7] + [tr[0]]
        union = [0]*256
        for z in range(1,256):
            b = z & -z
            union[z] = union[z-b] | req[b.bit_length()-1]
        w = np.array([1 << (28-x.bit_count()) for x in union],dtype=np.int64)
        for i in range(8):
            h = 1 << i
            v = w.reshape(-1,2*h)
            v[:,:h] -= v[:,h:]
        assert min(w) >= 0 and w.sum() == 1 << 28
        O = np.array([i for i in range(128) if w[i] and i.bit_count() >= 3],dtype=int)
        I = np.flatnonzero(w[128:])
        j,k = np.nonzero((O[:,None] & I[None,:])==0)
        profit = int(w[O].sum())
        rows = np.r_[np.full(len(O),256),O[j],128+I]
        cols = np.r_[O,128+I[k],np.full(len(I),257)]
        cap = np.r_[w[O],np.full(len(j),profit+1),w[128+I]]
        g = coo_matrix((cap,(rows,cols)),shape=(258,258)).tocsr()
        ans.append(profit-int(maximum_flow(g,256,257).flow_value))
    return tuple(ans)

def full_weights(tr):
    w = {U:1}
    for i in range(28):
        avoids = sum(1 << t for t,b in enumerate(tr) if not (b >> i & 1))
        v = w.copy()
        for t,c in w.items():
            z = t & avoids
            if z:
                v[z] = v.get(z,0)+c
        w = v
    star = 1 << (28-tr[0].bit_count())
    assert all(sum(c for t,c in w.items() if t >> j & 1)==star for j in range(28))
    assert w[U]==1 and all((1<<j) in w for j in range(28))
    return w,star

def full_root(w,star):
    # Taking every outside class forces every inside class except U: for
    # every missing t there is a singleton outside signature {t}. Certify
    # the matching upper bound by a sparse flow using only genuine arcs.
    out = sorted((t for t in w if not (t&1)), key=lambda t:(-w[t],-t.bit_count(),t))
    ins = sorted((t for t in w if t&1 and t!=U),key=lambda t:(-t.bit_count(),t))
    O = np.array(out,dtype=np.uint32)
    ow = np.array([w[t] for t in out],dtype=np.int64)
    iw = np.array([w[t] for t in ins],dtype=np.int64)
    left = ow.copy()
    rr,cc = [],[]
    unmet = 0
    for j,t in enumerate(ins):
        demand = w[t]
        for k in np.flatnonzero(((O&t)==0) & (left>0)):
            take = min(demand,int(left[k]))
            left[k] -= take
            demand -= take
            rr.append(int(k))
            cc.append(j)
            if not demand:
                break
        unmet += demand
    profit = int(ow.sum())
    a,b = len(out),len(ins)
    src,snk = a+b,a+b+1
    rows = np.r_[np.full(a,src),np.asarray(rr,dtype=int),a+np.arange(b)]
    cols = np.r_[np.arange(a),a+np.asarray(cc,dtype=int),np.full(b,snk)]
    cap = np.r_[ow,np.full(len(rr),star+1),iw]
    g = coo_matrix((cap,(rows,cols)),shape=(snk+1,snk+1)).tocsr()
    f = int(maximum_flow(g,src,snk).flow_value)
    assert star-1-unmet <= f <= star-1
    return (profit-star+1,profit-f),len(rr)

def leaf_certificate(r,tr,star):
    F = {i for i,x in enumerate(r) if x==L}
    p = r[0].bit_count()
    all_extra = sum(comb(4,i)*127**(4-i) for i in range(len(F)+1,5))
    assert all_extra < star

    # Otherwise one family member has exactly |F| full rows. Normalize
    # these to F. Every other member contains F because a common translate
    # with this member has to use all those full rows.
    labels = [1]*7 if p==1 else [1,2,1,2,1,2,3]
    words = [sum(1 << (7*y+x) for y in range(4) if y not in F
                 for x in range(7) if (a&labels[x]).bit_count()%2)
             for a in range(1<<p)]
    assert len(set(words))==1<<p
    assert {u^v for u in words for v in words}==set(words)
    assert len({u&tr[0] for u in words})==1<<p
    hits = [min((u&b).bit_count() for b in tr) for u in words[1:]]
    assert min(hits)>0
    # Every two different members of one code coset differ on every
    # translate, so their signatures are disjoint. Each cell has one pivot.
    # This certifies all leaves of branching on disjoint outside pairs:
    # selecting k outside omissions forces k distinct pivot deletions.
    cells = (1 << (28-7*len(F))) // len(words)
    assert cells==star
    return all_extra,hits

jobs = []
for P in (1,3):
    for H in range(1,8):
        r = (P,)+tuple(L if (H>>(i-1))&1 else 0 for i in range(1,4))
        tr = translates(r)
        g = old_gains(tr)
        assert max(g)>0
        jobs.append((max(g),r,g,tr))
print("oriented positive targets",len(jobs),
      "after also quotienting vertical reversal",
      len({min(r,(r[0],r[3],r[2],r[1])) for _,r,_,_ in jobs}),flush=True)
for _,r,g,tr in sorted(jobs,reverse=True):
    w,star = full_weights(tr)
    bounds,arcs = full_root(w,star)
    alt,hits = leaf_certificate(r,tr,star)
    print("B",r,"coset gains",g,"all signatures",len(w),
          "full root gain [lower,upper]",bounds,"flow arcs",arcs,
          "extra-full branch <=",alt,"nonzero codeword min hits",hits,
          "exact compatible gain",0,"maximum",star,flush=True)
```
