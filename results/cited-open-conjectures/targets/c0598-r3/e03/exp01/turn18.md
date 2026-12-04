```python
from itertools import combinations as C
from functools import lru_cache
from collections import Counter
import networkx as nx
import numpy as np
import time

# Complete the folded-residual branches at order 21. For Delta=7,
# R has order 13 and contains a catalogued 12-core; for Delta=6,
# R has order 14 and contains a 12-core or the irreducible 13-core.
# Permit zero edges from a residual extension vertex to its core.
K0=(3602,2437,1610,3348,809,3280,2852,1826,218,213,173,107)
K1=(3618,2437,1802,3220,2856,1425,3968,618,118,213,109,91)
K2=(7186,4997,3594,6484,1833,6800,5768,3426,154,118,213,173,107)

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def extend(A,m):
    b=1<<len(A)
    return tuple(z|(b if m>>i&1 else 0) for i,z in enumerate(A))+(m,)

def comp(A,S):
    seen=fr=S&-S
    while fr:
        z=0
        for i in bits(fr): z|=A[i]
        fr=z&S&~seen; seen|=fr
    return seen

def guard(A,R):
    while R:
        U=comp(A,R); R^=U
        while U&(U-1):
            for i in bits(U):
                N=(A[i]|1<<i)&U
                if any(not N&~(A[j]|1<<j) for j in bits(N^(1<<i))):
                    U^=1<<i; break
            else: return False
    return True

def paths(A,k,root=None,one=True):
    out=[]
    def visit(q,W):
        v=q[-1]
        if len(q)==k:
            if root is not None or q[0]<v: out.append(q)
            return
        for w in bits(W&A[v]):
            visit(q+(w,),W&~A[v]&~(1<<w))
            if one and out: return
    for v in range(len(A)) if root is None else (root,):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if one and out: break
    return out

@lru_cache(None)
def kernel_masks(K,degree,root):
    n=len(K); count=1<<n; universe=(1<<count)-1; ok=universe
    V=[]
    for i in range(n):
        step=1<<i
        V.append(((1<<step)-1)*(universe//((1<<(2*step))-1))<<step)
    for k in ((4,5) if root else (5,)):
        for q in C(range(n),k):
            S=sum(1<<i for i in q); parts=[]
            while S:
                z=comp(K,S); parts.append(z); S^=z
            if len(parts) not in ((1,) if k==4 else (1,2)): continue
            ends=[]
            for B in parts:
                deg=[(i,(K[i]&B).bit_count()) for i in bits(B)]
                if len(deg)==1: ends.append([deg[0][0]]); continue
                leaves=[i for i,d in deg if d==1]
                if len(leaves)!=2 or max(d for i,d in deg)>2: break
                ends.append(leaves)
            else:
                masks=([1<<a for a in ends[0]] if len(ends)==1 else
                       [(1<<a)|(1<<b) for a in ends[0] for b in ends[1]])
                for m in masks:
                    cut=universe
                    for i in q: cut&=V[i] if m>>i&1 else universe^V[i]
                    ok&=~cut
    return tuple(m for m in bits(ok) if m.bit_count()<=degree and
                 all(K[i].bit_count()<degree+(1 if root else 0) for i in bits(m)))

@lru_cache(None)
def perms(K):
    G=nx.Graph()
    G.add_nodes_from(range(len(K)))
    G.add_edges_from((i,j) for i,z in enumerate(K) for j in bits(z) if i<j)
    return tuple(tuple(1<<p[i] for i in G) for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())

def game(A,t,F):
    n=len(A); N=[z|1<<i for i,z in enumerate(A)]; I=[list(bits(m)) for m in N]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for a in range(t):
        sh=[1]*t; sh[a]=n
        T&=np.array([F&~m for m in N],dtype=np.uint32).reshape(sh)
    while True:
        D=np.zeros_like(T)
        for v in bits(F): D|=((T>>v)&1)*np.uint32(N[v]&F)
        for a in range(t):
            X=np.moveaxis(D,a,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,a)
        U=T&D
        if np.array_equal(T,U): return T
        T=U

def residuals(K,m,d):
    k=len(K); P=perms(K); L=kernel_masks(K,d,False)
    def image(p,s): return sum(p[i] for i in bits(s))
    seen=set()
    for a in L:
        if a in seen: continue
        seen.update(image(p,a) for p in P)
        A=extend(K,a)
        if m==k+1:
            yield A
            continue
        assert m==k+2
        stab=[p for p in P if image(p,a)==a]; seen2=set()
        for b in L:
            if b in seen2 or b<a: continue
            seen2.update(image(p,b) for p in stab)
            if any(K[i].bit_count()+2>d for i in bits(a&b)): continue
            for edge in (0,1):
                if edge and max(a.bit_count(),b.bit_count())>=d: continue
                R=extend(A,b|(edge<<k))
                if not paths(R,6): yield R

def test(K,m,d,end):
    Z=Counter(); k=len(K); F=(1<<m)-1; V=range(m)
    base=kernel_masks(K,d-1,True); G0=tuple(1<<i for i in V)
    for R in residuals(K,m,d):
        if time.monotonic()>end: return "PARTIAL",Z
        Z["R_presentations"]+=1
        if comp(R,F)!=F: continue
        Z["connected_R"]+=1
        cap=[d-z.bit_count() for z in R]
        assert min(cap)>=0
        slots=sum(cap)
        if slots<2*d: continue
        forbidden=sum(1<<i for i in V if cap[i]==0)
        good=[]
        for a in base:
            if a&forbidden: continue
            for y in range(1<<(m-k)):
                s=a|(y<<k)
                if s&forbidden or not 2<=s.bit_count()<=min(d-1,slots-2*(d-1)): continue
                S=extend(R,s)
                if paths(S,5,m) or paths(S,6): continue
                if any(guard(S,F&~(z|1<<i)) for i,z in enumerate(S)): continue
                Z["single_tables"]+=1
                if np.all(game(S,2,F)): good.append(s)
        if not good: continue
        Z["R_with_single"]+=1
        if slots<min(s.bit_count() for s in good)*d: continue
        @lru_cache(None)
        def pair(s,t):
            mask=0
            for e in (0,1):
                if e and max(s.bit_count(),t.bit_count())+2>d: continue
                S=extend(extend(R,s),t|(e<<m))
                if paths(extend(S,3<<m),6): continue
                Z["pair_tables"]+=1
                if np.all(game(S,2,F)): mask|=1<<e
            return mask
        def pack(start,P):
            if len(P)==d:
                yield P; return
            for j in range(start,len(good)):
                s=good[j]
                if any(cap[i]<1 for i in bits(s)): continue
                if any(not pair(y,s) for y in P): continue
                for i in bits(s): cap[i]-=1
                yield from pack(j,P+(s,))
                for i in bits(s): cap[i]+=1
        for P in pack(0,()):
            Z["full_packs"]+=1
            if Z["full_packs"]<=3: print("pack",R,P,flush=True)
            A=R
            for s in P: A=extend(A,s)
            A=extend(A,((1<<d)-1)<<m)
            pairs=list(C(range(d),2))
            def complete(i,A):
                if time.monotonic()>end: raise TimeoutError
                if i<len(pairs):
                    u,v=pairs[i]; a=m+u; b=m+v
                    for e in bits(pair(P[u],P[v])):
                        if not e: complete(i+1,A); continue
                        if max(A[a].bit_count(),A[b].bit_count())>=d: continue
                        B=list(A); B[a]|=1<<b; B[b]|=1<<a
                        complete(i+1,tuple(B))
                    return
                Z["completions"]+=1
                if paths(A,6): return
                Z["P6_free"]+=1; full=(1<<len(A))-1
                if any(guard(A,full&~(A[a]|A[b]|1<<a|1<<b)) for a,b in C(range(len(A)),2)): return
                hist=[len(paths(A,j,one=False)) for j in range(2,7)]
                if not hist[-2]: return
                Z["three_cop_tables"]+=1; T=game(A,3,full)
                if np.all(T):
                    from itertools import combinations_with_replacement
                    print("COUNTEREXAMPLE",A,"P2..P6",hist,"T",
                          [int(T[p]) for p in combinations_with_replacement(range(len(A)),3)],flush=True)
                    raise SystemExit
            try: complete(0,A)
            except TimeoutError: return "PARTIAL",Z
    return "EXHAUSTED",Z

end=time.monotonic()+274
for K,m,d in [(K0,13,7),(K1,13,7),(K2,14,6),(K0,14,6),(K1,14,6)]:
    if time.monotonic()>end-4: break
    t=time.monotonic()
    status,Z=test(K,m,d,end)
    print("order 21, kernel",(K0,K1,K2).index(K),"|R|",m,"Delta",d,status,dict(Z),
          "sec",round(time.monotonic()-t,2),flush=True)
```
