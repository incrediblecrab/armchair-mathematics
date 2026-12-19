```python
from pathlib import Path
import pickle, itertools as it, shutil, time
import numpy as np
work=Path("/tmp/harborth15_li_mk5tx")
exec((work/"lib.py").read_text())
with (work/"data.pkl").open("rb") as f: shapes,bounds=pickle.load(f)
print("Compiler:",shutil.which("g++") or shutil.which("clang++"),flush=True)

src=r'''
import itertools as it
import numpy as np
from functools import lru_cache
G3=[tuple((a*(p%3)+b*(p//3)+u)%3+3*((c*(p%3)+d*(p//3)+v)%3) for p in range(9))
    for a,b,c,d in it.product(range(3),repeat=4) if (a*d-b*c)%3 for u,v in it.product(range(3),repeat=2)]
assert len(set(G3))==432
@lru_cache(None)
def supports(k):
    seen=set()
    out=[]
    for I in it.combinations(range(9),k):
        if I in seen: continue
        orb=set(tuple(sorted(g[i] for i in I)) for g in G3)
        seen.update(orb)
        H=sorted(set(tuple(I.index(g[i]) for i in I) for g in G3 if all(g[i] in I for i in I)))
        out.append((I,np.array(H,dtype=np.int8)))
    return out
def parts(n,k,low=1,high=25):
    if k==0:
        if n==0: yield ()
        return
    for m in range(max(low,n-high*(k-1)),min(high,n//k)+1):
        for rest in parts(n-m,k-1,m,high):
            yield (m,)+rest
@lru_cache(None)
def residues(k):
    r=np.array(list(it.product(range(3),repeat=k)),dtype=np.int16)
    return r,np.array([3**i for i in range(k)],dtype=np.int32)
def arrangements(ms):
    k=len(ms)
    # Choose indices in increasing order for equal sizes, then take the
    # stabilizer-orbit minimum of the labelled profile on this support.
    for I,H in supports(k):
        seen=set()
        def fill(i,used,P):
            if i==k:
                x=np.empty(k,dtype=np.int8)
                x[P]=ms
                t=tuple(x)
                if t not in seen:
                    seen.update(map(tuple,x[H]))
                    yield I,tuple(int(v) for v in x)
                return
            lo=P[-1]+1 if i and ms[i]==ms[i-1] else 0
            for z in range(lo,k):
                if not used>>z&1:
                    yield from fill(i+1,used|1<<z,P+[z])
        yield from fill(0,0,[])
def countvec(ms):
    k=len(ms)
    # Track bounded compositions with sum exactly 15; no geometrical filter here.
    out=[]
    def f(i,r,P):
        if i==k-1:
            if r<=ms[i]: out.append((*P,r))
        else:
            for j in range(max(0,r-sum(ms[i+1:])),min(ms[i],r)+1):
                f(i+1,r-j,(*P,j))
    f(0,15,())
    return np.array(out,dtype=np.int8)
def screen(k,shapes,bounds):
    from collections import Counter
    ctr=Counter(); rem=[]
    for ms in parts(29,k):
        if any(m not in bounds for m in ms):
            ctr['one fiber']+=sum(1 for _ in arrangements(ms))
            continue
        J=countvec(ms)
        Q=sum(np.array(bounds[m],dtype=np.int16)[J[:,i]]-1 for i,m in enumerate(ms))
        J=J[(Q[:,0]>=24)&(Q[:,1]>=4)]
        _,rad=residues(k)
        codes=np.unique((J%3)@rad)
        T=((codes[:,None]//rad)%3).astype(np.int16)
        for I,x in arrangements(ms):
            # T is indexed in the order of the sorted sizes, not by support order.
            ix=np.array([i for _,i in sorted(zip(x,I))],dtype=np.int16)
            if np.any((T@(ix%3)%3==0)&(T@(ix//3)%3==0)):
                ctr['Kneser']+=1
            else:
                rem.append((I,x))
    return dict(ctr),rem
'''
(work/"profiles.py").write_text(src)
exec(src)
for k in (4,5):
    t=time.monotonic()
    c,r=screen(k,shapes,bounds)
    with (work/f"rem{k}.pkl").open("wb") as f: pickle.dump(r,f)
    from collections import Counter
    print(k,"exclusions",c,"remaining",len(r),"on supports",Counter(I for I,x in r),"seconds",round(time.monotonic()-t,1),flush=True)
    print("remaining size multisets",Counter(tuple(sorted(x)) for I,x in r).most_common(35),flush=True)
```
