```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

# Finite completions with a known three-cop obstruction as an induced
# subgraph, but NOT assumed to retain its cop number. Exhaust all P6-free
# extensions of the Petersen graph by up to two vertices, including cases
# where a leaf has no private witness. Test the actual unrestricted game.
E = tuple(combinations(range(4), 2))
P = tuple(combinations(range(5), 2))
def bits(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x -= z
def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)
A0 = tuple(sum(1<<j for j,q in enumerate(P) if not set(p)&set(q)) for p in P)
aut = [tuple(P.index(tuple(sorted((p[i],p[j])))) for i,j in P)
       for p in permutations(range(5))]
def tr(m,p):
    return sum(((m>>v)&1)<<j for j,v in enumerate(p))
bad = {}
for p in permutations(range(6)):
    k=sum(1<<t for t,(i,j) in enumerate(combinations(range(5),2)) if abs(p[i]-p[j])==1)
    bad.setdefault(k,set()).add(sum(1<<i for i in range(5) if abs(p[i]-p[5])==1))
@lru_cache(None)
def coord(n,j):
    h=1<<j
    return (((1<<(1<<n))-1)//((1<<h)+1))<<h
@lru_cache(None)
def cube(n,I,m):
    z=(1<<(1<<n))-1
    for t,i in enumerate(I):z &= coord(n,i) if m>>t&1 else ~coord(n,i)
    return z
def ext(A):
    n=len(A);z=(1<<(1<<n))-1
    for I in combinations(range(n),5):
        k=sum(((A[i]>>j)&1)<<t for t,(i,j) in enumerate(combinations(I,2)))
        for m in bad.get(k,()):z&=~cube(n,I,m)
    return z

@lru_cache(None)
def canon(b):
    B=[sum(1<<v for v in range(4) if v!=u and b>>E.index(tuple(sorted((u,v))))&1) for u in range(4)]
    seen=1
    for _ in range(3):seen|=sum(0 for _ in ())|__import__('functools').reduce(int.__or__,(B[v] for v in bits(seen)),0)
    if seen!=15:return None
    d=max(z.bit_count() for z in B)
    return min(sum(((B[p[i]]>>p[j])&1)<<t for t,(i,j) in enumerate(E))
               for p in permutations(range(4)) if B[p[0]].bit_count()==d)
def descriptors(A):
    n=len(A);full=(1<<n)-1;N=[x|1<<i for i,x in enumerate(A)]
    out={}
    for s,adj in enumerate(A):
        for L in combinations(bits(adj),4):
            q=(s,)+L
            if (N[s]|N[L[0]]|N[L[1]]|N[L[2]]|N[L[3]])!=full:continue
            b=canon(sum(1<<t for t,(i,j) in enumerate(E) if not A[L[i]]>>L[j]&1))
            if b is None:continue
            safe=full&~N[s]
            private=0;edge=0
            for i,l in enumerate(L):
                z=safe&A[l]
                for j,h in enumerate(L):
                    if i!=j:z&=~A[h]
                private+=bool(z)
                rem=safe&~N[l]
                edge+=any(A[x]&rem for x in bits(rem))
            score=(private,edge)
            if b not in out or score>out[b][0]:out[b]=(score,q)
    return out
def game(A,k):
    n=len(A);full=(1<<n)-1
    N=[m|1<<i for i,m in enumerate(A)]
    T=np.full((n,)*k,full,dtype=np.uint32)
    for axis in range(k):
        shape=[1]*k;shape[axis]=n
        T&=np.array([full^m for m in N],dtype=np.uint32).reshape(shape)
    ct=np.array(list(combinations_with_replacement(range(n),k))).T
    hist=[]
    while True:
        S=T[tuple(ct)]
        hist.append((sum(int(s).bit_count() for s in S),int(np.count_nonzero(S==0))))
        if not T.any():return True,hist
        R=np.zeros_like(T)
        for i,m in enumerate(N):R|=((T>>i)&1)*np.uint32(m)
        for a in range(k):
            X=np.moveaxis(R,a,0)
            Y=np.stack([np.bitwise_and.reduce(X[list(bits(m))],axis=0) for m in N])
            R=np.moveaxis(Y,0,a)
        U=T&R
        if np.array_equal(T,U):return hist[-1][1]>0,hist
        T=U
def connected(A):
    seen=1
    while True:
        t=seen
        for v in bits(seen):t|=A[v]
        if t==seen:return seen==(1<<len(A))-1
        seen=t
def retract(A):
    n=len(A)
    if n==10:return ()
    N=[m|1<<v for v,m in enumerate(A0)]
    opt=[[v for v,m in enumerate(N) if not (A[h]&1023)&~m] for h in range(10,n)]
    if n==11:return (opt[0][0],) if opt[0] else None
    return next(((i,j) for i in opt[0] for j in opt[1] if not A[10]>>11&1 or N[i]>>j&1),None)
def pcount(A,k):
    def dfs(v,z,d):
        t=A[v]&z
        if d==1:return t.bit_count()
        return sum(dfs(w,z&~(A[v]|(1<<v)),d-1) for w in bits(t))
    return sum(dfs(v,((1<<len(A))-1)^(1<<v),k-1) for v in range(len(A)))//2
assert not pcount(A0,6) and not game(A0,2)[0] and game(A0,3)[0]
cnt=Counter(); shape=Counter();best={};candidates=[]
def process(A,tail):
    n=len(A);cnt[n,"P6free"]+=1
    if not connected(A):return
    cnt[n,"connected"]+=1
    D=descriptors(A)
    if not D:return
    cnt[n,"target"]+=1
    N=[m|(1<<i) for i,m in enumerate(A)]
    full=(1<<n)-1
    dom=next((c for c in combinations(range(n),3) if N[c[0]]|N[c[1]]|N[c[2]]==full),None)
    ret=retract(A)
    if dom is not None:
        cnt[n,"dominating triple"]+=1
        win=True
    else:
        cnt[n,"needs game"]+=1
        win,_=game(A,3)
    if not win:
        assert not pcount(A,6)
        candidates.append((tail,D,game(A,3)[1]))
    for b,(sc,q) in D.items():
        shape[n,b]+=1
        rank=(ret is not None,sc[0],sc[1],dom is None,-n)
        if b not in best or rank>best[b][0]:
            best[b]=rank,tail,q,ret,dom
process(A0,())
seen=set()
for x in bits(ext(A0)):
    if x in seen:continue
    orbit={tr(x,p) for p in aut};seen.update(orbit)
    A=add(A0,x);process(A,(x,))
    stabilizer=[p+(10,) for p in aut if tr(x,p)==x]
    seen2=set()
    for y in bits(ext(A)):
        if y in seen2:continue
        seen2.update(tr(y,p) for p in stabilizer)
        process(add(A,y),(x,y))
print("Counts use orbits fixing the ordered added vertices, not unmarked graph isomorphism.")
print("counts",dict(cnt),"target shape incidences",dict(sorted(shape.items())))
print("actual nonempty three-cop fixed points for every opening:",candidates)
for b,(rank,tail,q,ret,dom) in sorted(best.items()):
    A=A0
    for m in tail:A=add(A,m)
    # Independent twins preserve P6-freeness (P6 has no twin pair).
    # If a residual contains an edge, its two fibers induce a C4.
    H=tuple(sum(3<<(2*j) for j in bits(a)) for a in A for _ in range(2))
    print("shape",b,"Petersen extension masks",tail,"(s,leaves)",q,
          "(has retract,private leaves,residuals with edge,no dominating triple,-n)",rank,
          "retraction extra images",ret,"dominating triple",dom,
          "P6 counts original/double",pcount(A,6),pcount(H,6),
          "double unrestricted k=2,3",[game(H,k) for k in (2,3)],flush=True)
```
