```python
from itertools import combinations, product
from collections import Counter
from math import comb, isqrt
import numpy as np

# A separate reproducible catalogue: all subsets of size >=9 of the cone
# over the {-1,0,1}-level affine G2 arrangement. Allow ANY nice singleton,
# not just the line at infinity.
dirs=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
A=[(0,0,1)]+[(a,b,-c) for a,b in dirs for c in (-1,0,1)]
N=len(A); FULL=(1<<N)-1
def mask(it): return sum(1<<i for i in it)
def bits(m):
    while m:
        u=m&-m; yield u.bit_length()-1; m-=u
def cross(a,b):
    return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3] for i in range(3))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
L0=set(); T0=set()
for i,a in enumerate(A):
    for j,b in enumerate(A):
        if i==j: continue
        d=cross(a,b); e=cross(d,a)
        v=[dot(d,u) for u in A]; w=[dot(e,u) for u in A]
        L0.add(mask(k for k,x in enumerate(v) if not x))
        for s,t in product((-1,1),repeat=2):
            m=mask(k for k,(x,y) in enumerate(zip(v,w)) if (s*x or t*y)<0)
            T0.update((m,m|1<<i))
assert len(T0)==2+2*sum(f.bit_count()-1 for f in L0)
assert max(f.bit_count() for f in L0)<9
def table(dst):
    out=[0]*(1<<len(dst))
    for m in range(1,len(out)):
        u=m&-m; out[m]=out[m-u]|dst[u.bit_length()-1]
    return out
gens=[]
for f in (lambda a,b,c:(3*b-a,b,c),lambda a,b,c:(a,a-b,c)):
    dst=[]; flip=0
    for v in A:
        w=f(*v); neg=w not in A
        j=A.index(tuple(-x for x in w) if neg else w); dst.append(1<<j)
        if neg: flip|=1<<j
    lo,hi=table(dst[:10]),table(dst[10:])
    assert {(lo[m&1023]|hi[m>>10])^flip for m in T0}==T0
    gens.append((lo,hi))
def colors(E,h,L):
    hb=1<<h; adj={i:[] for i in bits(E^hb)}; higher=[]
    for f in L:
        if f&hb:
            it=bits(f^hb); i=next(it); edges=((i,j,0) for j in it)
        elif f.bit_count()==2:
            i,j=bits(f); edges=((i,j,1),)
        else:
            higher.append(f); continue
        for i,j,z in edges: adj[i].append((j,z)); adj[j].append((i,z))
    seen={}; comp=[]
    for i in adj:
        if i in seen: continue
        seen[i]=0; todo=[i]; p=[0,0]
        for j in todo:
            c=seen[j]; p[c]|=1<<j
            for k,z in adj[j]:
                if k not in seen: seen[k]=c^z; todo.append(k)
                elif seen[k]!=(c^z): return
        comp.append(p)
    for tail in product((0,1),repeat=len(comp)-1):
        a=sum(p[c] for p,c in zip(comp,(0,)+tail)); b=E^hb^a
        if a and b and all(min((f&a).bit_count(),(f&b).bit_count())==1 for f in higher):
            yield a,b

def lattice(T,b,n):
    M=T^b; E=(1<<n)-1
    cl=np.full(1<<n,E,dtype=np.uint32); cl[M]=M
    for j in range(n):
        v=cl.reshape(-1,2,1<<j); v[:,0,:]&=v[:,1,:]
    present=np.zeros(1<<n,dtype=bool); present[M]=True
    return bool(present[cl[np.bitwise_or.outer(M,M)]].all())

seen=bytearray(1<<N); total=Counter(); prof=Counter(); surv=[]; notable=[]
for n in range(9,N+1):
    for ids in combinations(range(N),n):
        E=mask(ids)
        if seen[E]: continue
        orb=[E]; seen[E]=1
        for x in orb:
            for lo,hi in gens:
                y=lo[x&1023]|hi[x>>10]
                if not seen[y]: seen[y]=1; orb.append(y)
        wt=len(orb); total[n,"subsets"]+=wt
        L={f&E for f in L0 if (f&E).bit_count()>=2}
        R=1+sum(f.bit_count()-1 for f in L)
        # a+b=n-1 and (a+1)(b+1)=R are necessary, not sufficient.
        delta=(n+1)**2-4*R
        if delta<0 or isqrt(delta)**2!=delta or (n+1-isqrt(delta))%2: continue
        nice={}
        for h in ids:
            ps=list(colors(E,h,L))
            if ps: nice[h]=ps
        if not nice: continue
        total[n,"nice"]+=wt
        T=sorted({mask(j for j,i in enumerate(ids) if t>>i&1) for t in T0})
        assert len(T)==2*R
        S=set(T); TT=np.array(T,dtype=np.uint32); EE=(1<<n)-1; cache={}
        def islat(b):
            k=min(b,EE^b)
            if k not in cache: cache[k]=lattice(TT,k,n)
            return cache[k]
        for h,ps in nice.items():
            total[n,"pairs"]+=wt; hb=1<<ids.index(h)
            a,b=sorted(x.bit_count() for x in ps[0])
            assert (a+1)*(b+1)==R
            Q=tuple(min(d,a)-max(0,d-b)+1 for d in range(n))
            side=[t for t in T if not t&hb]; one=[]; joint=[]
            for B in side:
                if B^hb not in S: continue
                hist=[0]*n
                for t in side: hist[(t^B).bit_count()]+=1
                if tuple(hist)!=Q: continue
                one.append(B)
                if islat(B): joint.append(B)
            prof[len(one),len(joint)]+=wt
            if len(joint)!=len(one) and len(notable)<3:
                notable.append((ids,h,ps[0],one,joint))
            if not joint:
                surv.append((ids,h,ps[0],one,[B for B in side if islat(B)],wt))
    assert total[n,"subsets"]==comb(N,n)
    print("n/subsets/nice/pairs",n,*(total[n,k] for k in ("subsets","nice","pairs")),flush=True)
print("G2 cone: (U=Q, joint) -> labeled seed/singleton pairs:",sorted(prof.items()))
print("mixed joint/nonjoint matches:",notable)
print("survivors:",len(surv))
for row in surv[:25]: print("survivor",row)
```
