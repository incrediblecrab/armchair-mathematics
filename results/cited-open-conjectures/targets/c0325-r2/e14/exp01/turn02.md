```python
from pathlib import Path
src = r'''
from rank3_eight_profiles import *
from itertools import groupby

@lru_cache(None)
def rowopts(n,d,F,q):
    ks=tuple(sorted(set(F),reverse=True))
    def rec(i,left,v):
        if i==len(ks):
            if left==0 and sum(v)<=q-2:
                yield tuple(v)
            return
        k=ks[i]
        for x in range(min(left//(k-1),F.count(k))+1):
            yield from rec(i+1,left-x*(k-1),v+[x])
    return tuple(rec(0,n-d,[]))

@lru_cache(None)
def capseqs(n,q,idx):
    D,F,W=profiles(n,q)[idx]
    ks=tuple(sorted(set(F),reverse=True))
    T=tuple(F.count(k) for k in ks)
    if max(F)>len(D):
        return ()
    @lru_cache(None)
    def cls(d):
        opts=rowopts(n,d,F,q)
        def rec(start,left,use,cap):
            if not left:
                yield use,tuple(sorted(cap))
                return
            for i in range(start,len(opts)):
                v=opts[i]
                u=tuple(x+y for x,y in zip(use,v))
                if all(x<=t for x,t in zip(u,T)):
                    yield from rec(i,left-1,u,cap+(q-sum(v),))
        return tuple(set(rec(0,d,(0,)*len(T),())))
    @lru_cache(None)
    def allcls(i,left):
        if i==len(D):
            return {()} if not any(left) else set()
        ans=set()
        for v,cap in cls(D[i]):
            rem=tuple(x-y for x,y in zip(left,v))
            if min(rem)<0 or any(x>t*(len(D)-i-1) for x,t in zip(rem,T)):
                continue
            for tail in allcls(i+1,rem):
                ans.add(tuple(sorted(cap+tail)))
        return ans
    return tuple(sorted(allcls(0,tuple(k*t for k,t in zip(ks,T)))))

@lru_cache(maxsize=200000)
def pack(cap,F):
    # Every private line must witness at least one opposite crossing.
    if len(cap)>len(F) or sum(cap)<sum(F) or min(cap)<min(F) or max(cap)<max(F):
        return False
    @lru_cache(None)
    def rec(i,state):
        if i==len(F):
            return not any(fresh for left,fresh in state)
        k=F[i]
        if sum(fresh for left,fresh in state)>len(F)-i:
            return False
        for j,(left,fresh) in enumerate(state):
            if left<k or (j and state[j-1]==state[j]):
                continue
            ns=tuple(sorted(state[:j]+((left-k,False),)+state[j+1:]))
            if rec(i+1,ns):
                return True
        return False
    return rec(0,tuple((x,True) for x in cap))

def viable(n,q,i,G):
    return any(pack(c,G) for c in capseqs(n,q,i))

def pairsfrom(b,tag):
    return [tuple(map(int,x.split())) for x in Path(f"rank3_eight_{tag}_{b}.txt").read_text().splitlines()]
from pathlib import Path
'''
Path("rank3_eight_caps.py").write_text(src)
exec(src)
import importlib.util, shutil
print("canon/tools",{m:bool(importlib.util.find_spec(m)) for m in ['igraph','pynauty','rdkit','numba','pysat']},
      {m:shutil.which(m) for m in ['g++','labelg','dreadnaut','bliss']},flush=True)
for b in range(8,12):
    pro,op=profiles(8,b),profiles(b,8)
    pairs=pairsfrom(b,"pairs")
    p2=[(i,j) for i,j in pairs if viable(8,b,i,op[j][1]) and viable(b,8,j,pro[i][1])]
    Path(f"rank3_eight_cap_{b}.txt").write_text("".join(f"{i} {j}\n" for i,j in p2))
    print("b",b,"after line signatures + bidirectional nonempty bin packing",len(p2),
          "distinct profiles",len(set(i for i,j in p2)),len(set(j for i,j in p2)),flush=True)
    for side,ids in [(pro,{i for i,j in p2}),(op,{j for i,j in p2})]:
        shape={tuple(sorted((k for k in side[i][0]+side[i][1] if k>=3),reverse=True)) for i in ids}
        print("  unmarked shapes by largest clique",dict(sorted(Counter(max(s,default=2) for s in shape).items())),flush=True)
```
