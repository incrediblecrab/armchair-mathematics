```python
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

M=170532508

def bits(rows):
    return [int.from_bytes(v.tobytes(),"little")
            for v in np.packbits(rows,axis=1,bitorder="little")]

def indices(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def build(d):
    L,R=14-d,16-d
    z=[]
    for a in range(d+1):
        for b in range(d-a+1):
            for c in range(d-a-b+1):
                e=d-a-b-c
                h,t,s=e-a,c-b,b+c
                m=comb(d,a)*comb(d-a,b)*comb(d-a-b,c)
                for i in range(L+1):
                    for j in range(R+1):
                        r=d+h+i+j
                        I=h+max(abs(h),max(t,0))+max(0,2*i-L)+max(0,2*j-R)
                        if min(I,30-2*r+I)>=2:
                            z.append((a,b,c,e,i,j,h,t,s,r,m*comb(L,i)*comb(R,j)))
    raw=np.array(z,np.int64)
    a,b,c,e,i,j,h,t,s,r,w=raw.T
    P=(c+e+i>=8)&(b+e+j<=7)
    assert w[P].sum()==M
    E=np.empty((len(w),len(w)),bool)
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
    groups=sorted(groups.values(),key=lambda g:-int(w[g].sum()))
    reps=np.array([g[0] for g in groups])
    assert all(np.all(P[g]==P[g[0]]) for g in groups)
    return raw,groups,[int(w[g].sum()) for g in groups],P[reps],E[np.ix_(reps,reps)]

def experiment(d,seconds):
    start=monotonic()
    raw,groups,w,P,E=build(d)
    n=len(w)
    N=bits(E)
    full=(1<<n)-1
    pm=sum(1<<int(v) for v in np.flatnonzero(P))
    weightbits=[sum(1<<i for i,wi in enumerate(w) if (wi>>k)&1)
                for k in range(max(w).bit_length())]
    def wt(S):
        return sum((S&B).bit_count()<<k for k,B in enumerate(weightbits))
    assert wt(pm)==M
    # In a maximum independent set, absence of v excludes every u with
    # N(v) subset N(u). Positive weights suffice; no tie-breaking needed.
    desc=[]
    degree=E.sum(axis=1)
    for v in range(n):
        S=full
        for j in sorted(np.flatnonzero(E[v]),key=lambda k:degree[k]):
            S &= N[j]
            if S==(1<<v): break
        desc.append(S)
    print("start",d,"merged vertices",n,"nontrivial dominance pairs",
          sum(s.bit_count()-1 for s in desc),flush=True)

    def cover(C,stop):
        # Split integer profile weights among conflict cliques.  Early exit
        # only when this particular cover can no longer prove the target.
        lo=wt(C&pm)
        rem=w.copy()
        live=C
        paid=0
        while live:
            cand=live
            cl=[]
            while cand:
                v=(cand&-cand).bit_length()-1
                cl.append(v)
                cand &= N[v]
            delta=min(rem[v] for v in cl)
            paid+=delta
            for v in cl:
                rem[v]-=delta
                if P[v]: lo-=delta
                if not rem[v]: live ^= 1<<v
            if paid+lo>stop: return False
        return True

    def flowcheck(C):
        # Use the product already available at this node as the baseline.
        pin=np.fromiter(indices(C&pm),np.int32)
        out=np.fromiter(indices(C&~pm),np.int32)
        base=sum(w[k] for k in pin)
        supply=sum(w[k] for k in out)
        if base+supply<=M: return True
        if supply-(M-base)>base: return False
        O=E[np.ix_(out,pin)]
        ii,jj=np.nonzero(O)
        if len(ii)>150000: return False
        no,ni=len(out),len(pin)
        src=no+ni
        row=np.r_[np.full(no,src),ii,no+np.arange(ni)]
        col=np.r_[np.arange(no),no+jj,np.full(ni,src+1)]
        cap=np.r_[[w[v] for v in out],np.full(len(ii),M+1),[w[v] for v in pin]]
        G=coo_matrix((cap,(row,col)),shape=(src+2,src+2),dtype=np.int64).tocsr()
        val=int(maximum_flow(G,src,src+1).flow_value)
        return base+supply-val<=M

    nodes=0
    closed=[0,0,0]
    maxdepth=0
    frontier=[(full,0)]
    while frontier and monotonic()-start<seconds:
        C,depth=frontier.pop()
        nodes+=1
        maxdepth=max(maxdepth,depth)
        weight=wt(C)
        if weight<=M:
            closed[0]+=1
            continue
        if flowcheck(C):
            closed[1]+=1
            continue
        if cover(C,M):
            closed[2]+=1
            continue
        # Split where *both* children lose substantial weight. Bit-sliced
        # weighted population counts keep these scores entirely integral.
        best=0
        pivot=-1
        pool=list(indices(C))
        # Mix the heaviest with degree-quantiles to catch low-weight
        # dominators whose exclusion removes many expensive profiles.
        step=max(1,len(pool)//95)
        for v in dict.fromkeys(pool[:90]+pool[(depth%step)::step]):
            blocked=C&N[v]
            if not blocked: continue
            x=wt(blocked)
            y=wt(C&desc[v])
            score=min(x,y)*(3*max(x,y)+min(x,y))
            if score>best:
                best,pivot=score,v
        if pivot<0:
            pivot=next((v for v in pool if C&N[v]),-1)
        if pivot<0:
            data=raw[[i for v in pool for i in groups[v]]]
            i,j,h,t,s,r=data[:,4:10].T
            ai=az=30
            for ii,jj,hh,tt,ss,rr in data[:,4:10]:
                H=hh+h
                I=(H+np.maximum.reduce((abs(H),abs(tt+t),abs(ss-s))))//2
                I+=np.maximum(0,ii+i-(14-d))+np.maximum(0,jj+j-(16-d))
                ai=min(ai,int(I.min()))
                az=min(az,int((30-rr-r+I).min()))
            assert min(ai,az)>=2 and int(data[:,-1].sum())==weight
            print("WIN",d,weight,(ai,az),data[:,:6].tolist(),flush=True)
            return
        yes=C&~N[pivot]
        no=C&~desc[pivot]
        assert yes!=C and no!=C
        # Examine the child furthest from the known product first.
        for child in sorted((yes,no),key=lambda c:wt(c&pm),reverse=True):
            frontier.append((child,depth+1))
        if nodes in (100,1000,10000):
            print("progress",d,nodes,"depth",maxdepth,"terminal sum/flow/cover",
                  closed,"pending",len(frontier),flush=True)
    print("PROVED" if not frontier else "TIME-LIMIT",d,
          "lower",M,"upper",M if not frontier else max(M,max(wt(c) for c,_ in frontier)),
          "nodes",nodes,"leaves sum/flow/cover",closed,"maxdepth",maxdepth,
          "pending",len(frontier),"seconds",round(monotonic()-start,1),flush=True)

for d,budget in [(3,48),(12,58),(4,56),(7,60),(10,56)]:
    experiment(d,budget)
```
