```python
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

M = 170532508

def graph(d):
    L,R = 14-d,16-d
    z = []
    for a in range(d+1):
        for b in range(d-a+1):
            for c in range(d-a-b+1):
                e = d-a-b-c
                h,t,s = e-a,c-b,b+c
                mult = comb(d,a)*comb(d-a,b)*comb(d-a-b,c)
                for i in range(L+1):
                    for j in range(R+1):
                        r = d+h+i+j
                        D = max(abs(2*h), 2*abs(t) if t>=0 else 0)
                        I = (2*h+D)//2 + max(0,2*i-L)+max(0,2*j-R)
                        if min(I,30-2*r+I)>=2:
                            z.append((a,b,c,e,i,j,h,t,s,r,
                                      mult*comb(L,i)*comb(R,j)))
    a,b,c,e,i,j,h,t,s,r,w = np.array(z,dtype=np.int64).T
    P = (c+e+i>=8)&(b+e+j<=7)
    assert w[P].sum()==M
    E = np.empty((len(w),len(w)),dtype=bool)
    for k in range(len(w)):
        H = h[k]+h
        T = np.where((t[k]<0)|(t<0), abs(abs(t[k])-abs(t)), abs(t[k]+t))
        D = np.maximum.reduce((abs(H),T,abs(s[k]-s)))
        I = (H+D)//2 + np.maximum(0,i[k]+i-L)+np.maximum(0,j[k]+j-R)
        E[k] = (I<2)|(30-r[k]-r+I<2)
    assert np.array_equal(E,E.T) and not E.diagonal().any()
    assert not E[P][:,P].any()
    masks = [int.from_bytes(v.tobytes(),'little')
             for v in np.packbits(E,axis=1,bitorder='little')]
    # Identical open neighborhoods are independent twins and can be
    # taken together in any positive-weight optimum.
    groups = {}
    for k,m in enumerate(masks):
        groups.setdefault(m,[]).append(k)
    reps = np.array([g[0] for g in groups.values()])
    original = list(groups.values())
    w = np.array([w[g].sum() for g in original],dtype=np.int64)
    E = E[reps][:,reps]
    masks = [int.from_bytes(v.tobytes(),'little')
             for v in np.packbits(E,axis=1,bitorder='little')]
    return z,original,w,E,masks

def dominance(masks):
    # N(u) subset N(v) implies that a maximal selection containing v
    # contains u. Only add the cover relations of this partial order.
    order = sorted(range(len(masks)),key=lambda k:masks[k].bit_count())
    ancestors = [0]*len(order)
    edges = []
    for p,v in enumerate(order):
        used = 0
        mask = masks[v]
        for u in reversed(order[:p]):
            if not (used>>u)&1 and masks[u]&~mask==0:
                edges.append((v,u))
                used |= (1<<u)|ancestors[u]
        ancestors[v] = used
    return edges

def run(d,seconds):
    start = monotonic()
    rng = np.random.default_rng(20261203+d)
    z,groups,w,E,masks = graph(d)
    n = len(w)
    dom = dominance(masks)
    print("d, oriented, twins merged to, dominance arcs:",
          d,len(z),n,len(dom),flush=True)
    rr = np.repeat(np.arange(len(dom)),2)
    cc = np.asarray(dom,dtype=np.int32).reshape(-1)
    A = coo_matrix((np.tile([1,-1],len(dom)),(rr,cc)),
                   shape=(len(dom),n),dtype=np.int64).tocsr()
    rhs = np.zeros(len(dom),dtype=np.int64)
    seen = set()
    x = np.ones(n)
    best = int(w.sum())
    bestlo = M
    for it in range(90):
        if monotonic()-start>seconds:
            break
        cuts = {}
        for rep in range(5):
            noise = rng.random(n)
            score = x*(1+noise*(0.01,0.12,0.35,0.7,1.3)[rep])
            order = np.argsort(-score,kind='stable')
            order = order[x[order]>1e-8]
            if not len(order):
                break
            perm = E[np.ix_(order,order)]
            B = [int.from_bytes(v.tobytes(),'little')
                 for v in np.packbits(perm,axis=1,bitorder='little')]
            for j in range(len(order)):
                ids = [int(order[j])]
                rem = B[j]
                while rem:
                    k = (rem&-rem).bit_length()-1
                    ids.append(int(order[k]))
                    rem &= B[k]
                if len(ids)<2:
                    continue
                key = tuple(sorted(ids))
                if key in seen or key in cuts:
                    continue
                val = sum(x[q] for q in key)-1
                if val>1e-7:
                    cuts[key] = val
        # Exact lower bound: round to an actual independent set.
        for rep in range(8):
            order = np.argsort(-(x+0.001)*(0.6+rng.random(n))*(w**(0.2*(rep%4))))
            keep = []
            banned = 0
            for v_ in order:
                v = int(v_)
                if not (banned>>v)&1:
                    keep.append(v)
                    banned |= masks[v]
            lo = int(w[keep].sum())
            if lo>bestlo:
                bestlo = lo
                ids = [q for v in keep for q in groups[v]]
                ai=az=30
                L,R=14-d,16-d
                data=np.array([z[q] for q in ids],dtype=np.int64)
                _,_,_,_,i,j,h,t,s,r,_=data.T
                for ii,jj,hh,tt,ss,rank in data[:,[4,5,6,7,8,9]]:
                    H=hh+h
                    D=np.maximum.reduce((abs(H),abs(tt+t),abs(ss-s)))
                    I=(H+D)//2+np.maximum(0,ii+i-L)+np.maximum(0,jj+j-R)
                    ai=min(ai,int(I.min()))
                    az=min(az,int((30-rank-r+I).min()))
                assert min(ai,az)>=2 and int(data[:,-1].sum())==lo
                print("WIN",d,lo,ai,az,data[:,:6].tolist(),flush=True)
                return
        if not cuts:
            print("no new violated greedy clique; not an optimality proof",
                  "UB",best,"fractional variables",sum((x>1e-7)&(x<1-1e-7)),flush=True)
            break
        keys = sorted(cuts,key=cuts.get,reverse=True)[:max(180,min(900,n))]
        seen.update(keys)
        rows = np.repeat(np.arange(len(keys)),[len(q) for q in keys])
        cols = np.fromiter((k for q in keys for k in q),dtype=np.int32)
        Bmat = coo_matrix((np.ones(len(cols),dtype=np.int64),(rows,cols)),
                          shape=(len(keys),n)).tocsr()
        A = vstack((A,Bmat),format='csr')
        rhs = np.r_[rhs,np.ones(len(keys),dtype=np.int64)]
        res = linprog(-w/1e5,A_ub=A,b_ub=rhs,bounds=(0,1),method="highs-ds",
                      options={"time_limit":max(1.,seconds-(monotonic()-start))})
        if not res.success:
            print("LP stopped",res.message,"last certified UB",best,flush=True)
            break
        x = res.x
        # Nonnegative rational multipliers, with integer residual top-up
        # using x_i<=1. No optimality claim relies on floating point.
        den = 1000000
        y = np.maximum(0,np.rint(-res.ineqlin.marginals*1e5*den)).astype(np.int64)
        residual = w*den - A.T@y
        num = int(rhs@y)+int(np.maximum(0,residual).sum())
        best = min(best,num//den)
        if it%3==0 or best<=M:
            print("round,cliques,integer-certified UB,nonintegral variables:",
                  it+1,len(seen),best,int(sum((x>1e-7)&(x<1-1e-7))),flush=True)
        if best<=M:
            assert best==M
            print("PROVED d =",d,"maximum",M,"certificate numerator/denominator",
                  num,den,flush=True)
            break
    print("end d",d,"bounds",bestlo,best,"seconds",round(monotonic()-start,1),flush=True)

for d,budget in [(14,140),(1,55),(13,70)]:
    run(d,budget)
```
