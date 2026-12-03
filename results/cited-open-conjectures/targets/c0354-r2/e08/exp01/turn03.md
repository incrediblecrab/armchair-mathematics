```python
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, vstack

M = 170532508

def bits(E):
    return [int.from_bytes(row.tobytes(),"little")
            for row in np.packbits(E,axis=1,bitorder="little")]

def instance(d):
    L,R = 14-d,16-d
    z = []
    for a in range(d+1):
        for b in range(d-a+1):
            for c in range(d-a-b+1):
                e = d-a-b-c
                h,t,s = e-a,c-b,b+c
                m = comb(d,a)*comb(d-a,b)*comb(d-a-b,c)
                for i in range(L+1):
                    for j in range(R+1):
                        r = d+h+i+j
                        D = max(abs(2*h),2*max(t,0))
                        I = (2*h+D)//2+max(0,2*i-L)+max(0,2*j-R)
                        if min(I,30-2*r+I)>=2:
                            z.append((a,b,c,e,i,j,h,t,s,r,m*comb(L,i)*comb(R,j)))
    raw = np.array(z,dtype=np.int64)
    a,b,c,e,i,j,h,t,s,r,w = raw.T
    prod = (c+e+i>=8)&(b+e+j<=7)
    assert w[prod].sum()==M
    E = np.empty((len(w),len(w)),bool)
    for k in range(len(w)):
        H=h[k]+h
        T=np.where((t[k]<0)|(t<0),abs(abs(t[k])-abs(t)),abs(t[k]+t))
        I=(H+np.maximum.reduce((abs(H),T,abs(s[k]-s))))//2
        I+=np.maximum(0,i[k]+i-L)+np.maximum(0,j[k]+j-R)
        E[k]=(I<2)|(30-r[k]-r+I<2)
    assert not E.diagonal().any() and np.array_equal(E,E.T)
    groups={}
    for k,mask in enumerate(bits(E)):
        groups.setdefault(mask,[]).append(k)
    groups=sorted(groups.values(),key=lambda g:int(E[g[0]].sum()))
    reps=np.array([g[0] for g in groups])
    P=prod[reps]
    assert all(np.all(prod[g]==prod[g[0]]) for g in groups)
    return raw,groups,np.array([w[g].sum() for g in groups]),P,E[np.ix_(reps,reps)]

def implications(E,P):
    # For a fixed u, intersect N(j) over j in N(u); this gives exactly
    # the v with N(u) subset N(v). Only within-side relations are needed.
    masks=bits(E)
    n=len(masks)
    side=[sum(1<<int(i) for i in np.flatnonzero(P==s)) for s in (False,True)]
    sup=[]
    for u in range(n):
        S=side[int(P[u])] & ~((1<<(u+1))-1)
        for j in np.flatnonzero(E[u]):
            S &= masks[j]
            if not S: break
        sup.append(S)
    dom=[]
    for u,S in enumerate(sup):
        while S:
            bit=S&-S
            v=bit.bit_length()-1
            dom.append((v,u))
            S &= ~(bit|sup[v])
    return masks,dom

def solve(d,budget):
    start=monotonic()
    rng=np.random.default_rng(7630+d)
    raw,groups,w,P,E=instance(d)
    masks,dom=implications(E,P)
    n=len(w)
    pin,out=np.flatnonzero(P),np.flatnonzero(~P)
    no=len(out)
    EO=E[np.ix_(out,out)]
    EP=E[np.ix_(pin,out)]
    # Variables are actual occupancies, not product-relative differences.
    rr=np.repeat(np.arange(len(dom)),2)
    A=coo_matrix((np.tile([1,-1],len(dom)),(rr,np.asarray(dom,int).ravel())),
                 shape=(len(dom),n)).tocsr()
    rhs=np.zeros(len(dom),np.int64)
    seen=set()
    x=np.ones(n)
    best=int(w.sum())
    print("start d,total/oriented/merged,product,dominance",d,
          comb(d+3,3)*(15-d)*(17-d),len(raw),n,len(pin),len(dom),flush=True)
    for it in range(80):
        if monotonic()-start>=budget: break
        cuts={}
        def add(ids):
            key=tuple(sorted(ids))
            if key in seen or key in cuts or len(key)<2: return
            viol=sum(x[k] for k in key)-1
            if viol>1e-8: cuts[key]=viol
        for rep in range(6):
            noise=rng.random(no)
            score=x[out]*(1+(0.005,0.12,0.5,1.3,0.7,0.25)[rep]*noise)
            if rep==4: score*=w[out]**0.12
            if rep==5: score/=(1+EO.sum(axis=1))**0.16
            order=np.argsort(-score,kind="stable")
            order=order[x[out[order]]>1e-9]
            if not len(order): break
            V=out[order]
            om=bits(EO[np.ix_(order,order)])
            pm=bits(EP[:,order])
            # All these cliques are tight at the known optimum candidate P.
            for k,rem in enumerate(pm):
                ids=[int(pin[k])]
                while rem:
                    j=(rem&-rem).bit_length()-1
                    ids.append(int(V[j]))
                    rem &= om[j]
                add(ids)
            # Also seed at every outside vertex; choose a conflicting
            # product vertex by current LP value and break ties randomly.
            if rep in (0,2,4):
                po=np.argsort(-(x[pin]+1e-7)*(1+0.15*rng.random(len(pin))))
                cand=bits(EP[np.ix_(po,order)].T)
                for j,ps in enumerate(cand):
                    if not ps: continue
                    k=int(po[(ps&-ps).bit_length()-1])
                    ids=[int(pin[k]),int(V[j])]
                    rem=om[j]&pm[k]
                    while rem:
                        q=(rem&-rem).bit_length()-1
                        ids.append(int(V[q]))
                        rem &= om[q]
                    add(ids)
        if it:
            for rep in range(4):
                order=np.argsort(-(x+1e-8)*(1+0.3*rng.random(n))*w**(rep*0.08))
                keep=[]
                ban=0
                for vk in order:
                    v=int(vk)
                    if not (ban>>v)&1:
                        keep.append(v)
                        ban|=masks[v]
                value=int(w[keep].sum())
                if value>M:
                    data=raw[[i for v in keep for i in groups[v]]]
                    i,j,h,t,s,r=data[:,4:10].T
                    ai=az=30
                    for ii,jj,hh,tt,ss,rrr in data[:,4:10]:
                        H=hh+h
                        I=(H+np.maximum.reduce((abs(H),abs(tt+t),abs(ss-s))))//2
                        I+=np.maximum(0,ii+i-(14-d))+np.maximum(0,jj+j-(16-d))
                        ai=min(ai,int(I.min()))
                        az=min(az,int((30-rrr-r+I).min()))
                    assert min(ai,az)>=2 and int(data[:,-1].sum())==value
                    print("WIN",d,value,(ai,az),data[:,:6].tolist(),flush=True)
                    return
        if not cuts:
            print("separation stalled, not a proof",flush=True)
            break
        # Diversify by the product vertex anchoring the clique: a single
        # bottleneck cannot consume the whole batch.
        buckets={}
        for key in sorted(cuts,key=cuts.get,reverse=True):
            anchor=next(v for v in key if P[v])
            bucket=buckets.setdefault(anchor,[])
            if len(bucket)<4: bucket.append(key)
        keys=[q for bucket in buckets.values() for q in bucket]
        seen.update(keys)
        rows=np.repeat(np.arange(len(keys)),[len(q) for q in keys])
        cols=np.fromiter((i for q in keys for i in q),np.int32)
        B=coo_matrix((np.ones(len(cols),np.int64),(rows,cols)),shape=(len(keys),n)).tocsr()
        A=vstack((A,B),format="csr")
        rhs=np.r_[rhs,np.ones(len(keys),np.int64)]
        res=linprog(-w/1e5,A_ub=A,b_ub=rhs,bounds=(0,1),method="highs-ds",
                    options={"time_limit":max(1.,budget-(monotonic()-start))})
        if not res.success:
            print("LP stopped:",res.message,flush=True)
            break
        x=res.x
        den=10**6
        y=np.maximum(0,np.rint(-res.ineqlin.marginals*1e5*den)).astype(np.int64)
        # Bound every intermediate int64 sum before using sparse matmul.
        assert sum(map(int,y))+sum(map(int,w))*den<2**63
        num=int(rhs@y)+int(np.maximum(0,w*den-A.T@y).sum())
        best=min(best,num//den)
        assert best>=M
        if it%3==0 or best==M:
            print("d,round,rows,certified UB,elapsed",d,it+1,A.shape[0],best,
                  round(monotonic()-start,1),flush=True)
        if best==M:
            print("PROVED",d,"numerator",num,"denominator",den,
                  "nonzero constraint multipliers",int(np.count_nonzero(y)),flush=True)
            return
    print("OPEN",d,"rigorous interval",M,best,flush=True)

for d,budget in [(2,26),(3,50),(12,115),(4,84)]:
    solve(d,budget)
```
