```python
from pathlib import Path
from functools import lru_cache
from collections import Counter
import json

work = Path("/tmp/limb-schur-iom4g1pq")
Ls = (4393828086496,1464609362165,488203120721,162734373573,54244791190,18071626956,
      95877598841340315,30319158892655616,9587759884134031,3031915889265561,
      958775988413402,303191588926555,95877598841339,30319158892655,9391216425064)
P = 1 << 180

def determinants(k,d,a):
    # At x=a/P return P^(d+1) H_{d-1}(x), P^(d+2) H_d(x).
    prev,cur = a,a*a-k*P*P
    for _ in range(d):
        prev,cur = cur,a*cur-P*P*prev
    return prev,cur

@lru_cache(None)
def limb(k,d):
    lo,hi = 2*P,9*P
    assert determinants(k,d,lo)[1] < 0 < determinants(k,d,hi)[1]
    while hi-lo>1:
        mid=(lo+hi)//2
        if determinants(k,d,mid)[1]<0:
            lo=mid
        else:
            hi=mid
    return lo,hi

@lru_cache(None)
def ranked(k,j,bridge,rank):
    weights=tuple(w*P*P for w in ([k] if k else [])+[1]*bridge+([j] if j else []))
    def above(a):
        u,v,sgn,count=1,a,1,0
        for w in weights:
            u,v=v,a*v-w*u
            if v:
                s=1 if v>0 else -1
                count+=s!=sgn
                sgn=s
        return count
    lo,hi=0,9*P
    while hi-lo>1:
        mid=(lo+hi)//2
        if above(mid)>=rank:
            lo=mid
        else:
            hi=mid
    return lo

for n,L in enumerate(Ls,61):
    B=1 << (104 if n<=66 else 128)
    U=(L+3)*(P//B)
    win=10 if n<=65 else 11 if n<=74 else 12
    file=work/f"surv-{n}.json"
    if file.exists():
        rows=json.loads(file.read_text())
        assert all(t+u==0 for h,d,t,H,e,u in rows)
    else:
        # Without the previous run's files, independently cover *all* broom pairs.
        rows=[]
        for h in range(6,n//2+1):
            H=n-h
            for d in range(h):
                k=h-1-d
                if determinants(k,d,2*P)[1]>=0: continue
                for e in range(d if h==H else 0,H):
                    if determinants(H-1-e,e,2*P)[1]<0:
                        rows.append((h,d,0,H,e,0))
    cnt=Counter()
    final=[]
    for h,d,_,H,e,_ in rows:
        k,j=h-d-1,H-e-1
        lo,hi=limb(k,d)
        Lo,Hi=limb(j,e)
        if max(lo-Hi,Lo-hi)>=U:
            cnt['separated']+=1
            continue
        # x strictly above both poles and above min(r_i)+U.
        a=max(hi,Hi,min(hi,Hi)+U)+1
        v,w=determinants(k,d,a)
        V,W=determinants(j,e,a)
        assert min(v,w,V,W)>0
        if P*P*v*V>=w*W:
            cnt['resolvent']+=1
            continue
        p,q=sorted((k,j))
        bridge=d+1+e
        top=ranked(p,q,bridge,1)
        second=ranked(p,q,bridge,2)
        gl,gu=top-second-1,top-second+1
        if p==q==win:
            assert gl*B>=L*P and gu*B<=(L+2)*P
            cnt['winning_cut']+=1
        else:
            assert gl*B>(L+2)*P, ('unresolved',n,k,d,j,e,gl,gu)
            cnt['strict_loss']+=1
        final.append((k,d,j,e))
    assert cnt['winning_cut'] and sum(cnt.values())==len(rows)
    print(n, 'mass survivors' if file.exists() else 'all broom cuts',len(rows),
          dict(cnt),'after resolvents (k,d,j,e)',final,flush=True)
```
