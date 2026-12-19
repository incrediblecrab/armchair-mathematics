```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from time import monotonic
import numpy as np

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def add(A,m):
    return [a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A)]+[m]

def component(A,r,M):
    S=F=M&(1<<r)
    while F:
        nb=0
        for v in bits(F): nb|=A[v]
        F=nb&M&~S
        S|=F
    return S

def paths(A,t):
    n=len(A)
    def dfs(p,av):
        if len(p)==t:
            if p[0]<p[-1]: yield p
            return
        v=p[-1]
        for w in bits(A[v]&av):
            yield from dfs(p+(w,), av&~A[v]&~(1<<w))
    for v in range(n):
        yield from dfs((v,),((1<<n)-1)^(1<<v))

def cycles(A):
    def dfs(p,av):
        v=p[-1]; cand=A[v]&av
        if len(p)==5:
            for w in bits(cand&A[p[0]]):
                if p[1]<w: yield p+(w,)
            return
        if len(p)>1: cand&=~A[p[0]]
        for w in bits(cand):
            yield from dfs(p+(w,),av&~(1<<w)&(~A[v] if len(p)>1 else -1))
    for v in range(len(A)):
        yield from dfs((v,),((1<<len(A))-1)^((2<<v)-1))

def masks(A):
    n=len(A); pool=np.arange(1<<n,dtype=np.int32)
    for vs in combinations(range(n),5):
        S=sum(1<<v for v in vs)
        if any((A[v]&S).bit_count()>2 for v in vs): continue
        C=component(A,vs[0],S); D=S^C
        if D and component(A,next(bits(D)),D)!=D: continue
        e=[i for i in bits(C) if (A[i]&C).bit_count()<2]
        f=[i for i in bits(D) if (A[i]&D).bit_count()<2]
        for m in ([(1<<i)|(1<<j) for i in e for j in f] if D else [1<<i for i in e]):
            pool=pool[(pool&S)!=m]
    return list(map(int,pool))

def carrier(A,a,b,r):
    S=component(A,r,((1<<len(A))-1)&~((1<<a)|(1<<b)|A[a]|A[b]))
    while S&(1<<r):
        bad=sum(1<<v for v in bits(S) if any(not (A[v]&S&~A[d]) for d in bits(A[v]&~S)))
        if not bad: return True
        S&=~bad
    return False

def guarded(A,a,b,r):
    N=[m|1<<v for v,m in enumerate(A)]
    K=component(A,r,((1<<len(A))-1)&~(N[a]|N[b]))
    W=[K&~m for m in N]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in W))
        D=[]
        for m in W:
            u=0
            for v in bits(m): u|=N[v]
            D.append(u)
        T=W[:]
        for c in range(len(A)):
            for d in bits(N[c]): T[c]&=D[d]
        if W==T: return W,hist
        W=T

def certify(H,roots):
    J=H[:]
    for v in range(len(H)): J=add(J,J[v])
    n=len(J); full=(1<<n)-1
    N=[a|1<<i for i,a in enumerate(J)]
    for q in set(roots.values())|{(0,1,2,3,4,5)}:
        W,hist=guarded(J,q[1],q[2],q[5])
        assert W[q[3]]&(1<<q[5])
        if q==(0,1,2,3,4,5):
            print("  designated guarded history",hist,"3->4 replies",list(bits(W[4]&N[5])))
    p6=sum(1 for _ in paths(J,6))
    print("  order/edges/P6/connected",n,sum(a.bit_count() for a in J)//2,p6,component(J,0,full)==full)
    assert p6==0 and component(J,0,full)==full
    @lru_cache(None)
    def dil(m):
        u=0
        for i in bits(m): u|=N[i]
        return u
    rows=np.array(N,dtype=np.uint64)
    for k in (1,2,3):
        V=np.full((n,)*k,np.uint64(full))
        for ax in range(k):
            sh=[1]*k; sh[ax]=n
            V&=~rows.reshape(sh)
        I=tuple(map(np.array,zip(*combinations_with_replacement(range(n),k))))
        hist=[]
        while True:
            hist.append(sum(int(x).bit_count() for x in V[I]))
            if not hist[-1]: break
            vals,inv=np.unique(V,return_inverse=True)
            T=np.array([dil(int(x)) for x in vals],dtype=np.uint64)[inv].reshape(V.shape)
            for ax in range(k):
                M=T.swapaxes(0,ax)
                T=np.stack([np.bitwise_and.reduce(M[list(bits(u))],axis=0)
                            for u in N]).swapaxes(0,ax)
            T&=V
            if np.array_equal(T,V): break
            V=T
        print("  unrestricted",k,hist,"nonempty openings",np.count_nonzero(V[I]),"/",len(I[0]),flush=True)

for name,pins in [('empty',[42,64,164,146,137,0]),('even',[42,85,242,489,0])]:
    A=[(1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6)]
    for m in pins: A=add(A,m)
    b=len(A); pool=masks(A)
    if name=="empty":
        starts=[(2261,2459)]
    else:
        # Enumerate just the pairs for which the zero pin could lie on a C6:
        # the two new nonadjacent connectors must reach opposite ends of an
        # induced P3 of old vertices and miss its middle and opposite end.
        starts=[]
        p3=list(paths(A,3))
        pp=[m for m in pool if m>>(b-1)]
        for idx,m in enumerate(pp):
            candidates=[(1<<z,(1<<x)|(1<<y)) for p in p3 for x,y,z in (p,p[::-1])
                        if m&(1<<x) and not m&((1<<y)|(1<<z))]
            tt=[t for t in pp[idx:] if any(t&u and not t&v for u,v in candidates)]
            if not tt: continue
            H=add(A,m)
            good=set(masks(H))
            for t in tt:
                if t not in good: continue
                cs=list(cycles(add(H,t)))
                if len({v for C in cs for v in C})==b+2: starts.append((m,t))
    print(name,"two-pin seeds",starts,flush=True)
    total=0; found=False; best=0
    start=monotonic()
    for m,t in starts:
        H=add(add(A,m),t)
        for u in masks(H):
            if not u: continue
            J=add(H,u)
            total+=1
            if not carrier(J,1,2,5): continue
            cs=list(cycles(J))
            if len({v for C in cs for v in C})!=len(J): continue
            byroot=[[] for _ in J]
            for C in cs:
                for P in (C,C[::-1]):
                    for i,v in enumerate(P):
                        byroot[v].append(P[i:]+P[:i])
            @lru_cache(None)
            def ok(a,b,r): return carrier(J,a,b,r)
            roots={}
            for v in sorted(range(len(J)),key=lambda v:len(byroot[v])):
                for q in byroot[v]:
                    if ok(*sorted(q[1:3]),q[5]):
                        roots[v]=q
                        break
                if v not in roots: break
            best=max(best,len(roots))
            if len(roots)==len(J):
                print(name,"ALL ROOTS append",m,t,u,"then double every vertex",
                      "root cycles",[roots[i] for i in range(len(J))],flush=True)
                certify(J,roots)
                found=True
                break
        if found or monotonic()-start>85: break
    print(name,"third-pin templates tested",total,"all roots found",found,
          "longest successful least-options-first root prefix",best,flush=True)
```
