```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import factorial as fac, prod, gcd
from heapq import heappush, heappop
from time import monotonic

# Integer elimination with symbolic pin bits and NO stabilizer imposed on
# unknown counts. Eliminate one marker's moved-role variables first. For
# marker 12 use z[12,b] = multiplicity[b]*X[parent] - sum_{p<12} z[p,b].
# Its coverage follows from the integer row identity, verified below.
I=bytes(range(16)); T=list(combinations(range(16),2))
W=[(0,)+s for s in permutations((1,2,3))]
def canon(g,m):
    a=bytearray(I); seen=(1<<m)-1; k=m
    for i in range(m):
        j,v=i,g[i]
        while v>=m:
            seen|=1<<v; a[j]=k; j,k,v=k,k+1,g[v]
        a[j]=v
    ds=[]
    for i in range(m,16):
        if seen>>i&1 or g[i]==i: continue
        j,d=i,0
        while not (seen>>j&1):
            seen|=1<<j; j,d=g[j],d+1
        ds.append(d)
    for d in sorted(ds):
        for j in range(k,k+d-1): a[j]=j+1
        a[k+d-1]=k; k+=d
    return bytes(a)
@lru_cache(None)
def size(g,m):
    seen=0; c=Counter()
    for i in range(16):
        if seen>>i&1: continue
        j,d,b=i,0,False
        while not (seen>>j&1):
            seen|=1<<j; b|=j<m; j,d=g[j],d+1
        if not b: c[d]+=1
    return fac(16-m)//prod(d**v*fac(v) for d,v in c.items())
def parts(k,lo=2):
    if not k: yield ()
    for i in range(lo,k+1):
        for s in parts(k-i,i): yield (i,)+s
def gaps(k,m):
    if m==1: yield (k,)
    else:
        for i in range(k+1):
            for s in gaps(k-i,m-1): yield (i,)+s
def odds(m,cap):
    sig=[[],[]]
    for s in permutations(range(m)):
        sig[sum(i>j for i,j in combinations(s,2))&1].append(s)
    u=16-m
    for k in range(u+1):
        for r in range(k+1):
            for ls in parts(k-r):
                z=fac(u-k)*prod(d**a*fac(a) for d,a in Counter(ls).items())
                if fac(u)//z>cap:continue
                for ds in gaps(r,m):
                    for s in sig[(1-k+len(ls))%2]:
                        a=bytearray(I); v=m
                        for i,d in enumerate(ds):
                            j=i
                            for _ in range(d): a[j]=v; j,v=v,v+1
                            a[j]=s[i]
                        for d in ls:
                            for j in range(v,v+d-1):a[j]=j+1
                            a[v+d-1]=v;v+=d
                        yield bytes(a)
@lru_cache(None)
def fiber(o):
    f=Counter()
    for p in range(4,16):
        a=bytearray(o);a[4],a[p]=a[p],a[4]
        a=bytes(p if j==4 else 4 if j==p else j for j in a)
        f[canon(a,5)]+=1
    bs=sorted(f,key=lambda b:(b[4]!=4,b))
    assert bs[0][4]==4
    assert all(12*size(b,5)==v*size(o,4) and canon(b,4)==o for b,v in f.items())
    return [(b,f[b]) for b in bs]
@lru_cache(None)
def nb(g,m):
    a=bytearray(g); c=Counter()
    for i,j in T:
        a[i],a[j]=a[j],a[i];c[canon(a,m)]+=1;a[i],a[j]=a[j],a[i]
    r={}
    for b,v in c.items():
        w,t=divmod(size(g,m)*v,size(b,m));assert not t
        r[b]=w
    return r
def cyc(*ww):
    a=bytearray(I)
    for w in ww:
        for i,j in zip(w,w[1:]+w[:1]):a[i]=j
    return bytes(a)
pin={}
for i,w in enumerate(W):
    for k in range(5):
        h=cyc(w,(4,5)) if k==4 else cyc(w[:k+1]+(4,)+w[k+1:])
        pin[canon(h,4)]=5*i+k
def tag(o):
    if o==I:return -3
    if sum(i!=v for i,v in enumerate(o)) in (3,4):return -2
    return pin.get(o,-1)

def clean(r):return {j:a for j,a in r.items() if a}
def system(cap):
    Q5=sorted(odds(5,cap))
    Q4=sorted(set(odds(4,cap))|{canon(q,4) for q in Q5})
    O=sorted({o for q in Q4 for o in nb(q,4)})
    owner={b:(o,j,m) for o in O for j,(b,m) in enumerate(fiber(o))}
    # Columns 0=constant, 1..30=selected orbits, 31..60=mark incidences.
    # Substitute one selected center per row *over the integers*.
    X={o:61+j for j,o in enumerate(o for o in O if tag(o)==-1)}
    off=61+len(X)
    Z={b:off+j for j,b in enumerate(sorted(b for b,(o,k,m) in owner.items()
                                             if k and tag(o)==-1))}
    def putx(r,o,v):
        t=tag(o)
        if t==-3:r[0]+=v
        elif t==-1:r[X[o]]+=v
        elif t>=0:
            if t%5<4:r[1+t]+=v
            else:
                r[0]+=v
                for j in range(t-4,t):r[1+j]-=v
    rows=[]
    for q in Q5:
        r=Counter({0:-size(q,5)}); D=Counter();H=Counter()
        for b,a in nb(q,5).items():
            o,k,m=owner[b]
            if k:D[b]+=a
            else:
                H[o]+=a
                for c,h in fiber(o)[1:]:D[c]-=a
        chk=Counter({o:12*v for o,v in H.items()})
        for o,v in H.items():putx(r,o,v)
        for b,v in D.items():
            o,k,m=owner[b];chk[o]+=v*m
            t=tag(o)
            if t==-1:r[Z[b]]+=v
            if t>=0:r[31+t]+=v
        parent=canon(q,4);mult=dict(fiber(parent))[q]
        assert clean(chk)=={o:mult*v for o,v in nb(parent,4).items()}
        rows.append(clean(r))
    four=[]
    for q in Q4:
        r=Counter({0:-size(q,4)})
        for o,v in nb(q,4).items():putx(r,o,v)
        four.append(clean(r))
    return rows,four,off,len(Z)

# For each ±1 pivot, substitution gives an integral section. Dividing a
# whole homogeneous symbolic row by gcd preserves its integer solutions.
def eliminate(rows,lo,hi):
    R={i:r.copy() for i,r in enumerate(rows) if r}
    cols=defaultdict(set)
    for i,r in R.items():
        for j in r:
            if lo<=j<hi:cols[j].add(i)
    heap=[]; versions=Counter()
    def refresh(j):
        versions[j]+=1
        if not cols[j]:return
        cand=[i for i in cols[j] if abs(R[i][j])==1]
        if cand:
            i=min(cand,key=lambda i:(len(R[i]),i))
            heappush(heap,((len(cols[j])-1)*(len(R[i])-1),len(cols[j]),len(R[i]),
                           j,i,versions[j]))
    for j in list(cols):refresh(j)
    steps=[];divs=Counter()
    while heap:
        cost,dc,dr,j,i,ver=heappop(heap)
        if ver!=versions[j] or i not in R or abs(R[i].get(j,0))!=1:continue
        row=R.pop(i);sign=row[j]
        affected=set()
        for k in row:
            if lo<=k<hi:
                cols[k].discard(i);affected.add(k)
        for t in sorted(cols[j]):
            rt=R[t];a=rt[j]*sign
            for k,v in row.items():
                was=rt.get(k,0); val=was-a*v
                if val:rt[k]=val
                else:rt.pop(k,None)
                if lo<=k<hi:
                    if not was and val:cols[k].add(t)
                    if was and not val:cols[k].discard(t)
                    affected.add(k)
            if not rt:del R[t];continue
            d=0
            for v in rt.values():
                d=gcd(d,v)
                if d==1:break
            if d>1:
                for k in rt:rt[k]//=d
                divs[d]+=1
                affected.update(k for k in rt if lo<=k<hi)
        steps.append((j,row))
        for k in sorted(affected):refresh(k)
    rem=list(R.values())
    unresolved=[r for r in rem if any(lo<=j<hi for j in r)]
    return rem,steps,unresolved,divs

for cap in (110,2000):
    start=monotonic()
    r5,r4,off,nz=system(cap)
    r,st5,u5,d5=eliminate(r5,off,off+nz)
    print("cap",cap,"5row input/pivots/residual/unresolved",len(r5),len(st5),len(r),len(u5),
          "gcd divisions",dict(d5),"max residual width",max(map(len,r),default=0),flush=True)
    if u5:
        act={k for row in u5 for k in row if k>=off}
        print("marker core shape",len(u5),len(act),"pivot magnitudes",
              Counter(abs(v) for row in u5 for k,v in row.items() if k>=off).most_common(10),
              flush=True)
    incidence=[row for row in r if any(31<=j<=60 for j in row)]
    print("marker residual rows depending on symbolic incidence:",len(incidence),flush=True)
    if u5 or incidence:continue
    rem,st4,u4,d4=eliminate(r+r4,61,off)
    print("common input/pivots/residual/unresolved",len(r)+len(r4),len(st4),len(rem),len(u4),
          "gcd divisions",dict(d4),flush=True)
    if rem:
        print("common residual examples",[(len(x),sorted(x.items())[:12]) for x in rem[:4]],
              flush=True)
        continue
    # Back-substitute with free coordinates zero and random signed symbolic
    # inputs. Also check the last marker, fixed entirely by double counts.
    from random import Random
    rng=Random(945953)
    v={j:rng.randrange(-3,4) for j in range(1,61)};v[0]=1
    def back(v,steps):
        for j,row in reversed(steps):
            v[j]=-row[j]*sum(a*v.get(k,0) for k,a in row.items() if k!=j)
    def test(rows,v):return all(sum(a*v.get(k,0) for k,a in row.items())==0 for row in rows)
    back(v,st4);back(v,st5)
    assert test(r5+r4,v)
    print("UNIVERSAL SIGNED INTEGER LIFT: unit-pivot back-substitution verified;",
          "time",round(monotonic()-start,1),flush=True)
```
