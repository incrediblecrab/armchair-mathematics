```python
import numpy as np
from itertools import product
from time import monotonic

def search(q,I,J,K,seconds):
    start=monotonic()
    r=1+I+J+K
    m=r+2
    D=4*(q-1)-r
    T=r*q
    cutoff=T-4*(q-1)
    def raw(x,y):
        return [(I+J-1)*x+(J+K-1)*y]+[-x]*I+[-x-y]*J+[-y]*K+[x,y]
    def make_rows():
        rows=set()
        slopes=[(1,0),(0,1),(1,-1),(1,1)]
        if r==5:
            slopes += [(1,-2),(2,-1),(1,2),(2,1)]
        for a,b in slopes:
            for t in range(1,q):
                d=[(v+q//2)%q-q//2 for v in raw(t*a,t*b)]
                L=sum(map(abs,d))
                if L%2:
                    if L<=T:
                        rows.add(tuple(d))
                else:
                    for h,v in enumerate(d):
                        if v and L+q-2*abs(v)<=T:
                            d[h]=v-q if v>0 else v+q
                            rows.add(tuple(d))
                            d[h]=v
        return sorted(rows,key=lambda d:(sum(map(abs,d)),d))
    ds=np.array(make_rows(),dtype=np.int16)
    mag=np.abs(ds)
    slot=2*np.arange(m,dtype=np.int16)+(ds<0)
    cost=q-mag
    # If d fits, its exact maximum length at total deficit D is
    # 2*m*(q-1)-|d|_1-2*D+2*W, with W as computed below.
    need=((mag.sum(axis=1)-cutoff)//2).astype(np.int32)
    nodes=0
    worst=0
    opened=None
    def dfs(lo,hi):
        nonlocal nodes,worst,opened
        nodes+=1
        if nodes%32==1 and monotonic()-start>seconds:
            return 'limit'
        while True:
            rem=D-int(lo.sum())
            if rem<0 or int(hi.sum())<D or np.any(lo>hi):
                return 'closed'
            aa=lo[slot]
            bb=lo[slot^1]
            active=np.flatnonzero((aa<cost).all(axis=1) &
                     (np.minimum(bb,aa+mag).sum(axis=1)>=need))
            if not len(active):
                # If robust tests stalled, bisect the box. Prune boxes whose
                # minimum capacities already contain a particular padded d.
                hfit=(hi[slot[0]] if False else None)
                aa=hi[slot]
                bb=hi[slot^1]
                uppercharge=np.maximum(aa,bb-mag).sum(axis=1)
                # With capacities q-1-hi, this is the exact padding test.
                if np.any((aa<cost).all(axis=1) &
                          (2*m*(q-1)-mag.sum(axis=1)-2*uppercharge>=T)):
                    return 'closed'
                width=np.minimum(hi-lo,rem)
                h=int(np.argmax(width))
                if not width[h]:
                    opened=lo.tolist() if rem==0 else hi.tolist()
                    return 'open'
                mid=int(lo[h]+(width[h]+1)//2)
                lowhi=hi.copy()
                lowhi[h]=mid-1
                highlo=lo.copy()
                highlo[h]=mid
                ans=dfs(highlo,hi)
                return dfs(lo,lowhi) if ans=='closed' else ans
            s=slot[active]
            c=cost[active]
            inc=c-aa[active]
            valid=(c<=hi[s]) & (inc<=rem)
            cnt=valid.sum(axis=1)
            amin=cnt.min()
            if amin==0:
                return 'closed'
            if amin==1:
                inds=np.flatnonzero(cnt==1)
                rr,cc=np.nonzero(valid[inds])
                lo=lo.copy()
                np.maximum.at(lo,s[inds[rr],cc],c[inds[rr],cc])
                continue
            inds=np.flatnonzero(cnt==amin)
            score=np.where(valid[inds],inc[inds],10000).min(axis=1)
            w=inds[int(score.argmax())]
            options=sorted(zip(inc[w,valid[w]],s[w,valid[w]],c[w,valid[w]]),
                           reverse=True)
            worst=max(worst,len(options))
            hi=hi.copy()
            for _,h,v in options:
                l=lo.copy()
                l[h]=v
                ans=dfs(l,hi)
                if ans!='closed':
                    return ans
                hi[h]=v-1
            return 'closed'
    ans=dfs(np.zeros(2*m,dtype=np.int16),np.full(2*m,q-1,dtype=np.int16))
    details=None
    if ans=='open':
        # The short list is only a sufficient test. Check any surviving
        # singleton independently with *all* extra differences and lifts.
        caps=list(zip([q-1-z for z in opened[::2]],[q-1-z for z in opened[1::2]]))
        assert sum(a+b for a,b in caps)==(2*q-1)*r
        def exact():
            for x in range(-caps[-2][1],caps[-2][0]+1):
                for y in range(-caps[-1][1],caps[-1][0]+1):
                    rs=raw(x,y)
                    bits=1
                    mask=(1<<(T+1))-1
                    for h,(v,(a,b)) in enumerate(zip(rs,caps)):
                        nxt=0
                        for z in ((v,) if h>=r else range((v+b)%q-b,a+1,q)):
                            for t in range(abs(z),min(2*a-z,2*b+z)+1,2):
                                nxt|=bits<<t
                        bits=nxt&mask
                        if not bits: break
                    if bits>>T: return x,y
        hit=exact()
        ans='sample' if hit is not None else 'CANDIDATE'
        details=caps,hit
    return ans,nodes,len(ds),round(monotonic()-start,2),details

clock=monotonic()
for q,r,budget in [(27,5,16),(27,7,9),(81,5,15),(27,11,3),
                   (81,7,4),(27,13,2),(243,5,5)]:
    hist={}
    for i in range(1,r-2):
        for j in range(1,r-i-1):
            k=r-1-i-j
            if i>k: continue
            ans=search(q,i,j,k,budget)
            hist[ans[0]]=hist.get(ans[0],0)+1
            if r<=7 or ans[0]!='closed':
                print(q,r,(i,j,k),ans,flush=True)
            if ans[0]=='CANDIDATE' or monotonic()-clock>245:
                print('partial',q,r,hist,flush=True)
                raise SystemExit
    print('summary',q,r,hist,flush=True)
```
