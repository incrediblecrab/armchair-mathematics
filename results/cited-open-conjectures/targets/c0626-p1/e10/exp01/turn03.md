```python
import itertools as it
import json
from collections import Counter
import numpy as np

def vec(d):
    return (np.arange(3**d)[:, None] // (3**np.arange(d)) % 3).astype(np.int16)

occ = np.array(list(it.product(range(3), repeat=8)), dtype=np.int16)
sizes = occ.sum(axis=1)
cores, holes, full = [], [], []
for d in range(3, 8):
    r, m, q = d+1, 7-d, 3**d
    V = vec(d)
    pw = 3**np.arange(d)
    w = np.append(pw, 0)
    B = tuple(map(int,pw)) + (0,)
    bary = np.column_stack((V, (1-V.sum(axis=1))%3))
    swaps = [(bary[:,np.r_[0:i,i+1,i,i+2:r]] @ w).tolist() for i in range(d)]
    negadd = ((-V[:,None,:]-V[None,:,:])%3) @ pw if m else None
    seen, piv = set(), {}
    for E in it.combinations_with_replacement(range(q),m):
        if E in seen:
            continue
        U = B+E
        mult = Counter(U)
        if sum(2*n//3 for n in mult.values()) >= 2:
            continue
        if m and any(int(negadd[a,b]) in mult for a,b in it.combinations(mult,2)):
            continue
        stack = [E]
        seen.add(E)
        while stack:
            F = stack.pop()
            nbr = [tuple(sorted(s[x] for x in F)) for s in swaps]
            for j,x in enumerate(F):
                for i in np.flatnonzero(bary[x]):
                    i = int(i)
                    if (i,x) not in piv:
                        u = bary[:,i]*bary[x,i]%3
                        new = (bary-u[:,None]*bary[x])%3
                        new[:,i] = u
                        piv[i,x] = (new @ w).tolist()
                    p = piv[i,x]
                    nbr.append(tuple(sorted(p[y] for y in F[:j]+(B[i],)+F[j+1:])))
            for f in nbr:
                if f not in seen:
                    seen.add(f)
                    stack.append(f)
        s = ((occ @ V[list(U)])%3) @ pw
        if np.any((sizes==15)&(s==0)):
            continue
        if len(mult)==7:
            g = next(x for x,n in mult.items() if n==2)
            if np.any((sizes==6)&(s==0)&(occ[:,[i for i,x in enumerate(U) if x==g]].sum(axis=1)<=1)):
                continue
        ct = np.bincount(sizes*q+s,minlength=17*q).reshape(17,q)
        h = (ct==0).sum(axis=1)
        cores.append((d,E))
        holes.append(h)
        full.append(set(np.flatnonzero(h==0)))
assert Counter(d for d,E in cores)=={3:3,4:26,5:27,6:7,7:1}
print("PORTABLE CORE CATALOG (d, extra columns; indices start at zero):",json.dumps(cores),flush=True)

def parts(n,hi):
    if not n:
        yield ()
    for k in range(1,min(n,hi)+1):
        for p in parts(n-k,k):
            yield (k,)+p

keep=[]
for i,(d,E) in enumerate(cores):
    for p in parts(14,2*(7-d)+1):
        bits=1
        for k in p:
            bits |= bits<<k
        if all(not(0<=15-k<=14 and bits>>(15-k)&1) for k in full[i]):
            keep.append(i)
            break
print("after zero-total quotient atom partition test",Counter(cores[i][0] for i in keep),flush=True)

for i in list(keep):
    if cores[i][0]>4:
        continue
    assert cores[i][0]==4 and 12 in full[i]
    checked, viable = Counter(), Counter()
    forbidden_lengths=sum(1<<(15-k) for k in full[i] if 0<=15-k<=14)
    for f in range(4):
        V=vec(f)
        pw=3**np.arange(f)
        q=len(V)
        third=((-V[:,None,:]-V[None,:,:])%3) @ pw
        back=((V[None,:,:]-V[:,None,:])%3) @ pw
        B=(0,)+tuple(map(int,pw))
        def grow(S,xs):
            if len(S)>=7:
                for twice in it.combinations(S,14-len(S)):
                    a=V[list(S+twice)]
                    # The unique translation making the 14 projected terms sum to 0.
                    seq=(((a+a.sum(axis=0))%3) @ pw).tolist()
                    checked[f]+=1
                    dp=np.zeros(q,dtype=np.int32)
                    dp[0]=1
                    for x in seq:
                        dp |= dp[back[x]]<<1
                        if int(dp[0])&forbidden_lengths:
                            break
                    else:
                        viable[f]+=1
            if len(S)==14:
                return
            for j,x in enumerate(xs):
                bad={int(third[x,y]) for y in S}
                grow(S+(x,),tuple(y for y in xs[j+1:] if y not in bad))
        banned=set(B)|{int(third[x,y]) for x,y in it.combinations(B,2)}
        grow(B,tuple(x for x in range(q) if x not in banned))
    print("exceptional core",i,"quotient marked profiles",dict(checked),"viable",dict(viable),flush=True)
    if not viable:
        keep.remove(i)

def comps(n,q):
    for cut in it.combinations(range(n+q-1),q-1):
        yield tuple(b-a-1 for a,b in zip((-1,)+cut,cut+(n+q-1,)))

for d in (5,6,7):
    f=7-d
    V=vec(f)
    q=len(V)
    pw=3**np.arange(f)
    perms=[]
    for e in it.product(range(3),repeat=f*f):
        p=((V @ np.array(e,dtype=int).reshape(f,f))%3) @ pw
        if len(set(p.tolist()))==q:
            perms.append(p)
    ids=[i for i in keep if cores[i][0]==d]
    H=np.array([holes[i] for i in ids])
    seen=set()
    out=[]
    nprof=0
    for m in comps(14,q):
        if m in seen:
            continue
        ma=np.array(m)
        if np.any((ma @ V)%3):
            continue
        seen.update(tuple(ma[p]) for p in perms)
        nprof+=1
        a=np.flatnonzero(ma)
        mt=ma[a]
        sub=np.array(list(it.product(*(range(v+1) for v in mt))),dtype=np.int16)
        sz=sub.sum(axis=1)
        ix=(sz<=7)&np.all((sub @ V[a])%3==0,axis=1)
        z=sub[ix]
        req=np.zeros(17,dtype=int)
        lower=np.where((z>0)&(z<mt),np.maximum(mt-z+1,z+1),1).max(axis=1)
        np.maximum.at(req,15-sz[ix],lower)
        for j in np.flatnonzero(np.all(H>=req,axis=1)):
            out.append((ids[j],m))
    print("d",d,"zero-total quotient orbits",nprof,"trials",nprof*len(ids),"passing",len(out),
          "per-core",sorted(Counter(i for i,m in out).items()),flush=True)
    if len(out)<=150:
        print("portable passing profiles",json.dumps(out),flush=True)
    else:
        print("first passing profiles",json.dumps(out[:8]),flush=True)
```
