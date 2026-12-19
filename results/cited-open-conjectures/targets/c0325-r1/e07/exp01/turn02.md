```python
from math import comb
from functools import lru_cache
from itertools import combinations
from collections import Counter
import glob, os, tempfile, shutil, importlib.util
import numpy as np

def load(a,b):
    fn, = glob.glob(f"nice19_{a}_{b}_*.npz")
    with np.load(fn) as f:
        return [tuple(map(int,r)) for r in f["R"]], [tuple(map(int,r)) for r in f["B"]]

@lru_cache(None)
def degrees(P,m):
    n=len(P)//2
    groups=tuple(k for k,num in enumerate(P[:n],1) for _ in range(num))
    q=(0,)+P[n:]
    ks=tuple(k for k in range(3,n+1) if q[k])
    if any(k>len(groups) for k in ks):
        return ()
    # Mark one off-p k-line. Other off-p lines meet it in zero or one
    # colored point. Account exactly for the pairs going out of this line.
    for h in ks:
        targets={h*(n-h)-sum(g-1 for g in G) for G in combinations(groups,h)}
        bits=1
        for k in range(2,n+1):
            count=q[k]-(k==h)
            if not count:
                continue
            if h+k>n+1:
                return ()
            for _ in range(count):
                bits=(bits<<(k-1)) if h+k>n else (bits | bits<<(k-1))
        if not any(t>=0 and (bits>>t)&1 for t in targets):
            return ()

    target=tuple(k*q[k] for k in ks)
    groupopts={}
    for g in set(groups):
        others=list(groups)
        others.remove(g)
        others.sort(reverse=True)
        figs=[]
        def fig(j,left,v):
            if j<len(ks):
                k=ks[j]
                for i in range(min(q[k],left//(k-1))+1):
                    fig(j+1,left-i*(k-1),v+(i,))
                return
            d=left+sum(v)
            if d>m-2 or left>q[2] or any(d<k-1 and vj<q[k] for k,vj in zip(ks,v)):
                return
            # Gale-Ryser: distribute the neighbors on the d incident
            # off-p lines without repeating a through-p group on a line.
            if any(sum(others[:s])>left+sum(u*min(k-1,s) for k,u in zip(ks,v))
                   for s in range(1,len(others)+1)):
                return
            figs.append((v,left,d))
        fig(0,n-g,())
        opts=set()
        def group(i,start,total,twos,ds):
            if i==g:
                opts.add((total,tuple(sorted(ds))))
                return
            for j in range(start,len(figs)):
                v,f,d=figs[j]
                w=tuple(x+y for x,y in zip(total,v))
                if twos+f<=q[2] and all(x<=q[k] for k,x in zip(ks,w)):
                    group(i+1,j,w,twos+f,ds+(d,))
        group(0,0,(0,)*len(ks),0,())
        if not opts:
            return ()
        groupopts[g]=opts

    order=sorted(groups,key=lambda g:len(groupopts[g]))
    bounds=[tuple([0]*len(ks))]
    for g in reversed(order):
        bounds.append(tuple(x+max(w[j] for w,_ in groupopts[g]) for j,x in enumerate(bounds[-1])))
    cur={((0,)*len(ks),())}
    for i,g in enumerate(order):
        nxt=set()
        tail=bounds[len(order)-1-i]
        for w,ds in cur:
            for v,es in groupopts[g]:
                t=tuple(x+y for x,y in zip(w,v))
                if all(x<=y<=x+z for x,y,z in zip(t,target,tail)):
                    nxt.add((t,tuple(sorted(ds+es))))
        cur=nxt
        if not cur:
            break
    return tuple(sorted({ds for _,ds in cur}))

@lru_cache(None)
def pack(caps,large,twos):
    # A bin is (free capacity, still needs a witness).
    if sum(c for c,_ in caps)<sum(large)+2*twos or sum(t for _,t in caps)>len(large)+twos:
        return False
    if not large:
        return (all(c>=2 or not t for c,t in caps)
                and sum(t for _,t in caps)<=twos<=sum(c//2 for c,_ in caps))
    k=large[0]
    for i,(c,t) in enumerate(caps):
        if c<k or (i and caps[i-1]==caps[i]):
            continue
        nc=tuple(sorted(caps[:i]+caps[i+1:]+((c-k,False),)))
        if pack(nc,large[1:],twos):
            return True
    return False

@lru_cache(None)
def possible(dslist,m,Q):
    large=tuple(k for k in range(m,2,-1) for _ in range(Q[k-1]))
    return any(pack(tuple(sorted((m-d,True) for d in ds)),large,Q[1]) for ds in dslist)

for a,b in [(7,11),(8,10),(9,9)]:
    A,B=load(a,b)
    one=both=0
    kept=[]
    for i,(r,s) in enumerate(zip(A,B)):
        dr,db=degrees(r,b),degrees(s,a)
        if not dr or not db:
            continue
        one+=1
        if not possible(dr,b,s[b:]) or not possible(db,a,r[a:]):
            continue
        kept.append(i)
    print("type",(1,a,b),"input",len(A),"pass both one-color figure tests",one,
          "also pass both owner packings",len(kept),
          "distinct one-color profiles",len({A[i] for i in kept}),len({B[i] for i in kept}),flush=True)
    fd,path=tempfile.mkstemp(prefix=f"nicefig_{a}_{b}_",suffix=".npz",dir=".")
    os.close(fd)
    np.savez_compressed(path,R=np.array([A[i] for i in kept],np.int8).reshape(-1,2*a),
                       B=np.array([B[i] for i in kept],np.int8).reshape(-1,2*b))
    print("saved",os.path.basename(path),flush=True)
    pack.cache_clear()
print("canonical labeling modules",[(s,importlib.util.find_spec(s) is not None)
      for s in ("pynauty","igraph","rustworkx","rdkit")],
      "executables",[(s,shutil.which(s)) for s in ("dreadnaut","labelg","g++")])
```
