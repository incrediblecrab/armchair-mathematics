```python
import numpy as np
from itertools import combinations
from collections import Counter

# Top-down search: prescribe heavy planes, then compute the least integral
# line/plane heights forced by alternating two necessary flag inequalities.
pts = list(range(1,16))
lines = sorted({tuple(sorted((p,q,p^q))) for p,q in combinations(pts,2)})
planes = [tuple(p for p in pts if (p&t).bit_count()%2==0) for t in pts]
L = np.array(lines)-1
star = np.array([[i for i,l in enumerate(lines) if p in l] for p in pts])
above = np.array([[i for i,H in enumerate(planes) if set(l)<=set(H)] for l in lines])
pencil = np.array([[[i for i,l in enumerate(lines) if p in l and set(l)<=set(H)]
                    for p in H] for H in planes])
gens = [[((p<<1)&15)|(p>>3) for p in pts],
        [p^(2 if p&1 else 0) for p in pts],
        [(p&12)|((p&1)<<1)|((p&2)>>1) for p in pts]]
seen = {0}
reps = []
for m in range(1,32768):
    if m in seen: continue
    orbit,stack = {m},[m]
    while stack:
        x = stack.pop()
        for perm in gens:
            y = sum(1<<(perm[i]-1) for i in range(15) if x>>i&1)
            if y not in orbit: orbit.add(y); stack.append(y)
    seen.update(orbit)
    reps.append(m)
assert len(reps)==45

# All 51 relative placements of a single marked mixed plane type:
# 35 core lines + new, 15 core atoms + two new, or three new.
masks = np.repeat(reps,51)
labels = np.tile(np.arange(51),len(reps))
seeds = ((masks[:,None]>>np.arange(15))&1).astype(np.int32)
mixed = np.eye(51,dtype=np.int32)[labels]
def line_min(vals, extra, copies, a):
    # For every subset of incident planes of size k>=2, their height
    # sum is <= a+(k-1)c. For fixed #ordinary planes the strongest
    # bound uses the largest heights; the #extra copies can be taken
    # at an endpoint since the quotient is linear-fractional.
    s = np.sort(vals,axis=-1)[...,::-1].cumsum(axis=-1,dtype=np.int32)
    result = np.zeros_like(extra)
    if copies>=2:
        result = np.maximum(result,(copies*extra-a+copies-2)//(copies-1))
    for j in range(1,s.shape[-1]+1):
        v = s[...,j-1]
        if j>=2: result = np.maximum(result,(v-a+j-2)//(j-1))
        k = copies+j
        if k>=2: result = np.maximum(result,(v+copies*extra-a+k-2)//(k-1))
    return result
def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6
def flatpack(v): return [(int(i),int(v[i])) for i in np.flatnonzero(v)]
def save(store,key,record,limit):
    store.append((key,record))
    store.sort(key=lambda t:t[0])
    del store[limit:]
counts = Counter()
by_n = {n:Counter() for n in (3,4,5)}
neg,boundary = [],[]
for n in (3,4,5):
    n2,n3 = c2(n),c3(n)
    for t in range(2,7):
        for a in (2*t-1,2*t,2*t+1):
            for h in (t-1,t,t+1):
                ids = np.arange(len(masks))
                b = t*seeds
                f,e,g = h*mixed[:,:35],h*mixed[:,35:50],h*mixed[:,50]
                counts["seed configurations"] += len(ids)
                while len(ids):
                    c = line_min(b[:,above],f,n,a)
                    d = line_min(f[:,star],e,n-1,a)
                    z = line_min(e,g,n-2,a)
                    # These singleton-point lower bounds cannot decrease.
                    keep = ((c[:,star].sum(2)+n*d).max(1)<=a)&(d.sum(1)+(n-1)*z<=a)
                    if not keep.any(): break
                    ids,b,f,e,g,c,d,z = [v[keep] for v in (ids,b,f,e,g,c,d,z)]
                    bn = np.maximum(b,c[:,pencil].sum(3).max(2))
                    fn = np.maximum(f,np.maximum(c+d[:,L].max(2),d[:,L].sum(2)))
                    en = np.maximum(e,np.maximum(2*d,d+z[:,None]))
                    gn = np.maximum(g,2*z)
                    done = ~((bn!=b).any(1)|(fn!=f).any(1)|(en!=e).any(1)|(gn!=g))
                    if done.any():
                        ii = ids[done]
                        B,F,E,G,C,D,Z = [v[done] for v in (b,f,e,g,c,d,z)]
                        V = a**3-((B**3).sum(1)+n*(F**3).sum(1)+n2*(E**3).sum(1)+n3*G**3)
                        Q = c3(a-1)-(c3(B).sum(1)+n*c3(F).sum(1)+n2*c3(E).sum(1)+n3*c3(G))
                        for mu,k,T,X in ((1,n+3,B[:,above].sum(2)+n*F,C),
                                         (n,n+6,F[:,star].sum(2)+(n-1)*E,D),
                                         (n2,n+13,E.sum(1)[:,None]+(n-2)*G[:,None],Z[:,None])):
                            V += mu*(3*(T-a)*X**2-2*(k-1)*X**3).sum(1)
                            Q += mu*((T+1-a)*c2(X)-(k-1)*((X**3-X)//3)).sum(1)
                        for name,test in (("fixed point",np.ones(len(ii),bool)),
                                          ("positive V",V>0),("V>0 Q=0",(V>0)&(Q==0)),
                                          ("V>0 Q<0",(V>0)&(Q<0))):
                            by_n[n][name] += int(test.sum())
                        for test,store in (((V>0)&(Q<0),neg),((V>0)&(Q==0),boundary)):
                            jj = np.flatnonzero(test)
                            if not len(jj): continue
                            # Keep representatives from different parameter batches.
                            j = min(jj,key=lambda j:(int(Q[j]),-int(masks[ii[j]]).bit_count(),
                                                     -int(np.count_nonzero(C[j])),-int(V[j])))
                            i = ii[j]
                            rec = (n,a,t,h,int(masks[i]),int(labels[i]),int(V[j]),int(Q[j]),
                                   flatpack(C[j]),flatpack(D[j]),int(Z[j]),flatpack(B[j]),
                                   flatpack(F[j]),flatpack(E[j]),int(G[j]))
                            save(store,(int(Q[j]),-int(masks[i]).bit_count(),-int(V[j]),n),rec,5)
                    go = ~done
                    ids,b,f,e,g = [v[go] for v in (ids,bn,fn,en,gn)]
print(dict(counts),"by n",{k:dict(v) for k,v in by_n.items()})
print("records (n,a,core height,mixed height,dual mask,mixed index,V,Q,c,d,z,b,f,e,g)")
for name,store in (("negative",neg),("boundary",boundary)):
    print(name)
    for _,rec in store: print(rec)
```
