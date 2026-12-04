```python
import itertools as it
from collections import Counter
import numpy as np

# Spherical facial triangles, including 012. Local indices are the paper's.
F = [(0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
     (2,3,11),(2,11,10),(2,10,8),(2,8,1),(1,8,9),(1,9,7),
     (7,9,13),(9,8,13),(7,13,6),(13,8,10),(6,13,10),
     (6,5,12),(5,4,12),(4,3,11),(4,11,12),(12,11,10),(6,12,10)]
rims = [(0,1,7,2),(1,0,2,7),(0,2,1,3)]  # a,b,left seam,right seam
edges = lambda f: [tuple(sorted(e)) for e in it.combinations(f,2)]
inc = Counter(e for f in F for e in edges(f))
assert len(inc)==36 and set(inc.values())=={2}
assert [v for v in range(14) if sum(v in e for e in inc)==4]==[3,5,9]

C4 = range(4)
perms = list(it.permutations(C4))
cap = np.array([15 if m.bit_count()>=3 else m for m in range(16)],np.uint8)
rename = {}
for r in it.product(C4,repeat=4):
    used = list(dict.fromkeys(r))
    p = tuple(used+[c for c in C4 if c not in used])
    rename[r] = (tuple(p.index(c) for c in r),
                 tuple(sum(1<<p[j] for j in C4 if m>>j&1) for m in range(16)))
canon = sorted({s for s,p in rename.values()})

def disk(t):
    rim=rims[t]
    deleted=tuple(sorted(rim[:2]))
    faces=[f for f in F if deleted not in edges(f)]
    es=Counter(e for f in faces for e in edges(f))
    assert len(faces)==22 and len(es)==35
    assert {e for e,n in es.items() if n==1}=={
        tuple(sorted((u,v))) for u in rim[:2] for v in rim[2:]}
    adj=[sorted(w for w in range(14) if tuple(sorted((v,w))) in es) for v in range(14)]
    assert min(map(len,adj))>=3
    interior=[v for v in range(14) if v not in rim]
    patterns=range(16 if t<2 else 8)  # rim[3]=v3 already protected in copy 3
    marked=[]
    touched=[]
    for p in patterns:
        protect={3,5,9}|{v for i,v in enumerate(rim) if p>>i&1}
        M={f for f in faces if protect.isdisjoint(f)}
        marked.append(M)
        touched.append({v for f in M for v in f})
    common=set.intersection(*marked)
    n=4**len(interior)
    ids=np.arange(n,dtype=np.uint32)
    raw={v:((ids>>(2*i))&3).astype(np.uint8) for i,v in enumerate(interior)}
    ok=np.ones(n,bool)
    def rainbow(c,f):
        i,j,k=f
        return (c[i]!=c[j]) & (c[i]!=c[k]) & (c[j]!=c[k])
    for f in common:
        ok &= rainbow(raw,f)
    base={v:d[ok] for v,d in raw.items()}
    n=int(ok.sum())
    del raw,ids,ok
    profiles=[{} for p in patterns]
    for r in canon:
        c={**base,**{v:np.full(n,h,np.uint8) for v,h in zip(rim,r)}}
        bits=[np.left_shift(np.uint8(1),c[v]) for v in range(14)]
        seen=[]
        for N in adj:
            m=np.zeros(n,np.uint8)
            for w in N:
                m |= bits[w]
            seen.append(cap[m])
        goodface={f:rainbow(c,f) for f in set.union(*marked)-common}
        for p in patterns:
            ok=np.ones(n,bool)
            for f in marked[p]-common:
                ok &= goodface[f]
            for v in interior:
                if v not in touched[p]:
                    ok &= seen[v]==15
            key=np.zeros(n,np.uint16)
            for i,v in enumerate(rim):
                if v in touched[p]:
                    key |= np.uint16(15<<(4*i))
                else:
                    key |= seen[v].astype(np.uint16)<<(4*i)
            keys,counts=np.unique(key[ok],return_counts=True)
            profiles[p][r]=[(tuple((int(k)>>(4*i))&15 for i in C4),int(s))
                             for k,s in zip(keys,counts)]
    print("copy",t+1,"baseline marks",len(marked[0]),"distinct markings",
          len({frozenset(M) for M in marked}),"canonical profile rows",
          sum(len(rows) for prof in profiles for rows in prof.values()),flush=True)
    return profiles,marked

data=[disk(t) for t in range(3)]

# Inclusion-exclusion for a nonempty open-neighbor color set M:
# [|M|>=3] = 1 - sum_pairs [M subset pair] + 2 sum_singletons [M subset singleton].
# Apply after union: containment in a common bound factors across pieces.
bounds=[15]+[m for m in range(1,15) if m.bit_count() in (1,2)]
w=lambda m: 1 if m==15 else (-1 if m.bit_count()==2 else 2)
sup=[[i for i,h in enumerate(bounds) if m&h==m] for m in range(16)]
nb=len(bounds)
W=np.array([w(u)*w(v) for u in bounds for v in bounds],dtype=object)

def tables(t,a,b,x=None):
    s=[h for h in bounds if ((1<<a)|(1<<b))&h==((1<<a)|(1<<b))]
    k=4*len(s)
    seam={(col,m):[(col*len(s)+i,w(h)) for i,h in enumerate(s) if (m&h)==m]
          for col in C4 for m in range(16)}
    profs=data[t][0]
    shape=[(len(profs),k),(len(profs),k,k),(k,len(profs))][t]
    tab=np.zeros((nb*nb,)+shape,dtype=np.int64)
    xb=0 if x is None else 1<<x
    for l,r in it.product(C4,repeat=2):
        if t==0 and x is not None and l!=1:
            continue
        key,relabel=rename[(a,b,l,r)]
        for p,prof in enumerate(profs):
            for masks,n in prof[key]:
                A,B,L,R=(relabel[m] for m in masks)
                if t==0:
                    if (L|xb).bit_count()<3: continue
                    A|=xb
                    B|=xb
                if t==2 and R.bit_count()<3: continue
                for i in sup[A]:
                    for j in sup[B]:
                        f=nb*i+j
                        if t==0:
                            for v,wt in seam[r,R]:
                                tab[f,p,v]+=n*wt
                        elif t==1:
                            for u,_ in seam[l,L]:
                                for v,wt in seam[r,R]:
                                    tab[f,p,u,v]+=n*wt
                        else:
                            for u,_ in seam[l,L]:
                                tab[f,u,p]+=n
    return tab

def join(a,b,tipped):
    mid=tables(1,a,b).astype(object)
    right=tables(2,a,b).astype(object)
    tail=mid @ right[:,None,:,:]
    ans=np.zeros((16,16,8),dtype=object)
    for x in (C4 if tipped else [None]):
        left=tables(0,a,b,x).astype(object)
        active=left.any(axis=(1,2)).astype(bool) & tail.any(axis=(1,2,3)).astype(bool)
        d=left[active,None,:,:] @ tail[active]
        ans+=(d*W[active,None,None,None]).sum(axis=0).transpose(1,0,2)
    assert np.all(ans>=0)
    return ans

def stats(name,d):
    least=d.min()
    at=tuple(int(i) for i in np.argwhere(d==least)[0])
    print(name,"patterns",d.size,"zeros",int((d==0).sum()),"baseline",d[0,0,0],
          "min",least,"first argmin",at,"argmin multiplicity",int((d==least).sum()),
          "max",d.max(),flush=True)

tip=join(0,2,True)
stats("tipped pinned (a,z1,b)=(0,1,2)",tip)
stats("tipped fully labeled",24*tip)
# Untipped: include all labeled choices, partitioned into the two color orbits
# of (a,b); do not impose any condition on z1 or assume a and b are different.
equal=4*join(0,0,False)
different=12*join(0,1,False)
stats("untipped a=b labeled contribution",equal)
stats("untipped a!=b labeled contribution",different)
stats("untipped fully labeled",equal+different)
```
