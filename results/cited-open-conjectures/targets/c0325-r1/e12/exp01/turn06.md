```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import gcd,isqrt
import numpy as np

def bits(m):
    return [i for i in range(m.bit_length()) if m>>i&1]
@lru_cache(None)
def lines(n,T):
    L={(1<<i)|(1<<j) for i in range(n) for j in range(i)}
    for m in T:
        for i,j in combinations(bits(m),2): L.remove(1<<i|1<<j)
    return tuple(sorted(L.union(T)))
def packs(L,k=0,used=0):
    yield ()
    for i in range(k,len(L)):
        if not used&L[i]:
            for h in packs(L,i+1,used|L[i]): yield (L[i],)+h
@lru_cache(None)
def table(sizes):
    n=sum(sizes);groups=[];off=0
    for s in sizes:
        groups.append(tuple(permutations(range(off,off+s))));off+=s
    a=np.asarray([sum(p,()) for p in product(*groups)],dtype=np.uint16)
    z=np.zeros((len(a),1<<n),dtype=np.uint8)
    for j in range(n): z[:,1<<j:2<<j]=z[:,:1<<j]|((1<<a[:,j:j+1]).astype(np.uint8))
    return z
def maps(n,T):
    c=(0,)*n
    while True:
        sig=[(c[i],tuple(sorted(tuple(sorted(c[j] for j in bits(m))) for m in T if m>>i&1))) for i in range(n)]
        ids={v:j for j,v in enumerate(sorted(set(sig)))}
        d=tuple(ids[v] for v in sig)
        if c==d:break
        c=d
    order=sorted(range(n),key=lambda j:c[j]);p=[order.index(i) for i in range(n)]
    def f(m):return sum(1<<p[i] for i in bits(m))
    def inv(m):return sum(1<<order[i] for i in bits(m))
    return f,inv,table(tuple(Counter(c)[i] for i in range(max(c)+1)))
def canon(n,T):
    if not T:return ()
    f,inv,z=maps(n,T);a=np.sort(z[:,[f(m) for m in T]],axis=1)
    for i in range(len(T)):
        if len(a)==1:break
        a=a[a[:,i]==a[:,i].min()]
    return tuple(map(int,a[0]))
def orbitpacks(n,T):
    f,inv,z=maps(n,T);target=sorted(f(m) for m in T)
    if T:z=z[np.all(np.sort(z[:,target],axis=1)==target,axis=1)]
    seen=set()
    for H in packs(lines(n,T)):
        if H in seen:continue
        if H and len(z)>1:
            val=np.unique(np.sort(z[:,[f(m) for m in H]],axis=1),axis=0)
            seen.update(tuple(sorted(inv(int(m)) for m in row)) for row in val)
        yield H
def marked():
    ts={()}
    for n in range(2,8):
        ts={canon(n+1,tuple(m for m in T if m not in H)+tuple(m|(1<<n) for m in H)) for T in ts for H in orbitpacks(n,T)}
    for T in sorted(ts):
        for H in orbitpacks(8,T):
            S=tuple(m for m in lines(8,T) if m not in H)
            if len(S)==11:yield T,H,S
def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def dot(x,y):return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]
def norm(v):
    g=gcd(*v)
    if g and v<(0,)*len(v):g=-g
    return tuple(a//g for a in v) if g else v
def rigid(T,H):
    U=tuple(m for m in T if m not in H)+tuple(m|256 for m in H)
    for F in combinations(range(9),4):
        mask=sum(1<<i for i in F)
        if any((l&mask).bit_count()>2 for l in U):continue
        A=dict(zip(F,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]))
        while len(A)<9:
            for j in bits(511^mask):
                ls=[l&mask for l in U if l>>j&1 and (l&mask).bit_count()>=2]
                if len(ls)>=2:break
            else:break
            L=[cross(*(A[i] for i in bits(l)[:2])) for l in ls[:2]]
            v=norm(cross(*L))
            if v==(0,0,0) or v in A.values():return
            A[j]=v;mask|=1<<j
        if len(A)==9:
            A=tuple(A[i] for i in range(9))
            if all((not dot(cross(A[i],A[j]),A[k]))==any(m>>i&m>>j&m>>k&1 for m in U)
                   for i,j,k in combinations(range(9),3)):return A
            return

# A moving point V is V0+t V1. Every determinant needed here has
# degree <=2; a root atom is represented by its primitive minimal polynomial.
INF="infinity"
GEN="transcendental"
ALL="identically zero"
@lru_cache(None)
def zeros(c,b,a):
    if a==b==c==0:return ALL
    roots=set()
    if not a:
        roots.add(INF)
        if b:roots.add(norm((c,b)))
    else:
        d=b*b-4*a*c
        if d>=0:
            s=isqrt(d)
            if s*s==d:
                roots.update([norm((b-s,2*a)),norm((b+s,2*a))])
            else:roots.add(norm((c,b,a)))
    return frozenset(roots)
def poly(V,W,Q):
    v,s=V;w,t=W
    return (dot(cross(v,w),Q),dot(cross(v,t),Q)+dot(cross(s,w),Q),dot(cross(s,t),Q))
def vanishes(z,r):
    return z==ALL or r in z

def analyze(A,S):
    # The anchor need not be tried on every line: exactly one blue lies
    # on EACH line, so choose the longest secant, then vary its blue over RP^1.
    m=max(S,key=lambda l:(l.bit_count(),l))
    I,J=bits(m)[:2]; U=(A[I],A[J])
    L={n:cross(*(A[i] for i in bits(n)[:2])) for n in S}
    pencils={norm(cross(A[i],A[8])) for i in range(8)}
    V=[];own=[];bad=[]
    families=[l for l in S if l!=m]
    def incidence(P,l):
        # Linear homogeneous form; at infinity evaluate only its leading coefficient.
        a,b=dot(P[0],l),dot(P[1],l)
        if a==b==0:return ALL
        return frozenset([norm((a,b))]) if b else frozenset([INF])
    invalid_u=[incidence(U,l) for l in list(pencils)+[L[n] for n in families]]
    for n in families:
        for j in bits(511^(n|m)):
            Q=A[j]
            P=tuple(cross(L[n],cross(u,Q)) for u in U)
            forbidden=[incidence(P,l) for l in list(pencils)+[L[h] for h in S if h!=n]]
            if ALL in forbidden:continue
            V.append(P);own.append(n);bad.append(forbidden)
    edge={};atoms={INF}
    for i,j in combinations(range(len(V)),2):
        if own[i]==own[j]:continue
        # A secant of two blues must have exactly one owner. Distinct,
        # valid points on different secants cannot coincide.
        zs=[zeros(*poly(V[i],V[j],q)) for q in A]
        edge[i,j]=zs
        for z in zs:
            if z!=ALL:atoms.update(z)
    # Exceptional vertex exclusions, including a failure of compatibility
    # with u when its ray passes through two owners.
    uz=[]
    for i in range(len(V)):
        zz=[zeros(*poly(U,V[i],q)) for q in A]
        uz.append(zz)
        for z in zz+bad[i]:
            if z!=ALL:atoms.update(z)
    for z in invalid_u:
        if z!=ALL:atoms.update(z)
    def maximum(adj,allowed):
        best=0
        def rec(c,k):
            nonlocal best
            if k>best:best=k
            while k+c.bit_count()>best:
                b=c&-c;c-=b;rec(c&adj[b.bit_length()-1],k+1)
        rec(allowed,0)
        return best
    hist=Counter();generic=None
    for r in [GEN,*atoms]:
        if any(vanishes(z,r) for z in invalid_u):continue
        allowed=sum(1<<i for i in range(len(V)) if not any(vanishes(z,r) for z in bad[i]) and
                    sum(vanishes(z,r) for z in uz[i])==1)
        adj=[0]*len(V)
        for (i,j),zs in edge.items():
            if allowed>>i&allowed>>j&1 and sum(vanishes(z,r) for z in zs)==1:
                adj[i]|=1<<j;adj[j]|=1<<i
        n=maximum(adj,allowed)
        if r==GEN:generic=n
        mult=2 if isinstance(r,tuple) and len(r)==3 else 1
        hist[n]+=mult
    return m,len(V),generic,sorted(hist.items())

alltypes=list(marked()); done=0
for T,H,S in alltypes:
    A=rigid(T,H)
    if A:
        done+=1
        print("T,H =",T,H,"red+p =",A,"anchor mask, candidate functions, generic clique, strata by clique =",analyze(A,S),flush=True)
print("rigid free-anchor types checked",done,"of",len(alltypes))
```
