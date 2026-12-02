```python
from pathlib import Path

Path("six_anchor_strata.py").write_text(r'''
from itertools import combinations_with_replacement
from functools import lru_cache
from math import gcd, lcm

@lru_cache(None)
def terms(t):
    return tuple(combinations_with_replacement(range(6),t))

def generic(L,D,t=3):
    r=len(D[0])-1
    b=1+2*t*max((abs(x) for row in D for x in row[1:]),default=0)
    n=L*b**r
    vals=[]
    for row in D:
        v=0
        for x in row:
            v=v*b+x
        vals.append(v%n)
    g=gcd(n,*vals)
    return n//g,tuple(v//g for v in vals)

@lru_cache(None)
def direction(v):
    g=gcd(*v)
    if not g:
        return 0,()
    if next(x for x in v if x)<0:
        g=-g
    return g,tuple(x//g for x in v)

def bez(a,b):
    if b==0:
        return abs(a), (1 if a>=0 else -1), 0
    g,x,y=bez(b,a%b)
    return g,y,x-(a//b)*y

@lru_cache(None)
def basis(v):
    r=len(v)
    cols=[tuple(int(i==j) for i in range(r)) for j in range(r)]
    w=list(v)
    for j in range(1,r):
        if not w[j]:
            continue
        a,b=w[0],w[j]
        g,x,y=bez(a,b)
        A,B=cols[0],cols[j]
        cols[0]=tuple(x*u+y*t for u,t in zip(A,B))
        cols[j]=tuple(-(b//g)*u+(a//g)*t for u,t in zip(A,B))
        w[0],w[j]=g,0
    assert w[0]==1
    return tuple(cols)

def slice_plane(L,D,v,p,q):
    M=basis(v)
    K=lcm(L,q)
    rows=[]
    for c,*a in D:
        b=[sum(x*y for x,y in zip(a,col)) for col in M]
        rows.append(((c*(K//L)+b[0]*p*(K//q))%K,*b[1:]))
    g=gcd(K,*(row[0] for row in rows))
    return K//g,tuple((row[0]//g,*row[1:]) for row in rows)

def strata(L,D,t,last=-1):
    if len(set(D))!=6:
        return
    yield L,D
    if len(D[0])==1:
        return
    S=[tuple(map(sum,zip(*(D[i] for i in ids)))) for ids in terms(t)]
    planes={}
    ix=0
    for i,A in enumerate(S):
        for j in range(i):
            B=S[j]
            g,v=direction(tuple(x-y for x,y in zip(A[1:],B[1:])))
            if g:
                den=L*abs(g)
                start=(B[0]-A[0])*(1 if g>0 else -1)
                for k in range(abs(g)):
                    p=(start+k*L)%den
                    h=gcd(p,den)
                    planes.setdefault((v,p//h,den//h),ix)
            ix+=1
    # The next cut must have the least index of an equality newly
    # forced on that component. Increasing indices select one path.
    for (v,p,q),ix in planes.items():
        if ix>last:
            K,E=slice_plane(L,D,v,p,q)
            yield from strata(K,E,t,ix)

def dsig(n,D):
    ids={}
    return bytes(ids.setdefault((x-y)%n,len(ids)) for x in D for y in D)

@lru_cache(None)
def poolsize(sig,anchor):
    dd=[sig[i:i+6] for i in range(0,36,6)]
    cols=tuple(sum(1<<dd[i][j] for i in range(6)) for j in range(6))
    # cols[j] encodes D-d_j. Distinct indices can give the same host.
    X=sum(1<<dd[i][0] for i in anchor)
    hosts=[j for j in range(6) if X&~cols[j]==0 and cols.index(cols[j])==j]
    if len(hosts)<3:
        return len(hosts),0
    hit=[0]*(1+max(sig))
    for i in range(6):
        for h in dd[i]:
            hit[h]|=1<<i
    stab=hit.count(63)
    pool={0}
    for A in range(1,64):
        if sum((A&~H)==0 for H in hit)<3*stab:
            continue
        inds=[i for i in range(6) if A>>i&1]
        for j in hosts:
            pool.add(sum(1<<dd[i][j] for i in inds))
    return len(hosts),len(pool)

def unpack(t):
    L=lcm(*(row[1] for row in t["D"]))
    D=tuple((a*(L//b)%L,*v) for a,b,*v in t["D"])
    return L,D
''')

import json, time
from collections import Counter
from six_anchor_strata import strata, generic, dsig, poolsize, unpack

templates=json.loads(Path("six_anchor_templates.json").read_text())
start=time.monotonic()
survivors=[]
total=Counter()
for i,t in enumerate(templates):
    L,D=unpack(t)
    a=tuple(t["anchor"])
    counts=Counter()
    sigs=set()
    sizes=Counter()
    for K,E in strata(L,D,2):
        n,V=generic(K,E)
        sig=dsig(n,V)
        sigs.add(sig)
        h,p=poolsize(sig,a)
        dim=len(E[0])-1
        counts["strata"]+=1
        if h<3:
            counts["few_hosts"]+=1
        elif p<=64:
            counts["small_pool"]+=1
        else:
            counts["survive_dim"+str(dim)]+=1
            sizes[p]+=1
            survivors.append([i,K,E])
    counts["signatures"]=len(sigs)
    total.update(counts)
    print(i,"k",t["k"],dict(counts),"large pools",dict(sorted(sizes.items())),"sec",round(time.monotonic()-start,1),flush=True)
Path("six_anchor_survivors.json").write_text(json.dumps(survivors))
print("TOTAL",dict(total),"retained",len(survivors))
```
