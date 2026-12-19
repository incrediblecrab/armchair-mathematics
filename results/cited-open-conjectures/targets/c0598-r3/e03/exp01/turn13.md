```python
from itertools import combinations as C, combinations_with_replacement as CW
from collections import Counter
from functools import lru_cache
import time, networkx as nx, numpy as np

# Remaining order-20 branch: C5 with exterior C4 witnesses, maximum degree 6.
# At a degree-6 guard v, the 13 vertices of R=G-N[v] must be connected
# in a minimum counterexample. An easy component could be deleted: project
# its robber to v in the smaller graph. At a shadow capture on v, park that
# cop; the other two win on the deleted component.
#
# If R has a fold r->w, some x adjacent to v misses r (else v folds to r).
# Every neighbor x of v meets R (else x folds to v). In R+x the fold can
# then be played against the projected robber. Hence R-r must be one of the
# two catalogued 12-vertex resistant graphs. Test even the larger case in
# which R contains either catalogued graph, without requiring the fold.

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def extend(A,m):
    b=1<<len(A)
    return tuple(z|(b if m>>i&1 else 0) for i,z in enumerate(A))+(m,)

def components(A,S):
    while S:
        R=fr=S&-S
        while fr:
            z=0
            for i in bits(fr): z|=A[i]
            fr=z&S&~R; R|=fr
        yield R
        S^=R

def guard(A,R):
    for S in components(A,R):
        while S&(S-1):
            for i in bits(S):
                N=(A[i]|1<<i)&S
                if any(not N&~(A[j]|1<<j) for j in bits(N^(1<<i))):
                    S^=1<<i; break
            else: return False
    return True

def paths(A,k,first=False,root=None):
    out=[]
    def visit(q,W):
        v=q[-1]
        if len(q)==k:
            if root is not None or q[0]<v: out.append(q)
            return
        for w in bits(W&A[v]):
            visit(q+(w,),W&~A[v]&~(1<<w))
            if first and out: return
    for v in range(len(A)) if root is None else (root,):
        visit((v,),((1<<len(A))-1)^(1<<v))
        if first and out: break
    return out

@lru_cache(None)
def columns(n):
    count=1<<n; universe=(1<<count)-1
    cols=[]
    for i in range(n):
        step=1<<i
        cols.append(((1<<step)-1)*(universe//((1<<(2*step))-1))<<step)
    return universe,cols

def attachments(A,rooted):
    # Bit m of the result says that inserting a vertex with open trace m
    # makes no P6; optionally also forbid any P5 starting at that vertex.
    n=len(A); U,V=columns(n); ok=U
    for k in ((4,5) if rooted else (5,)):
        for Q in C(range(n),k):
            S=sum(1<<i for i in Q); parts=list(components(A,S))
            if len(parts) not in ((1,) if k==4 else (1,2)): continue
            ends=[]
            for B in parts:
                deg=[(i,(A[i]&B).bit_count()) for i in bits(B)]
                if len(deg)==1: ends.append([deg[0][0]]); continue
                leaves=[i for i,d in deg if d==1]
                if len(leaves)!=2 or max(d for i,d in deg)>2: break
                ends.append(leaves)
            else:
                masks=([1<<a for a in ends[0]] if len(ends)==1 else
                       [(1<<a)|(1<<b) for a in ends[0] for b in ends[1]])
                for m in masks:
                    cut=U
                    for i in Q: cut&=V[i] if m>>i&1 else U^V[i]
                    ok&=~cut
    return ok

def game(A,t,F):
    n=len(A); N=[z|1<<i for i,z in enumerate(A)]
    I=[list(bits(m)) for m in N]
    T=np.full((n,)*t,F,dtype=np.uint32)
    for i in range(t):
        sh=[1]*t; sh[i]=n
        T&=np.array([F&~m for m in N],dtype=np.uint32).reshape(sh)
    while True:
        D=np.zeros_like(T)
        for v in bits(F): D|=((T>>v)&1)*np.uint32(N[v]&F)
        for i in range(t):
            X=np.moveaxis(D,i,0)
            D=np.moveaxis(np.stack([np.bitwise_and.reduce(X[J],axis=0) for J in I]),0,i)
        U=T&D
        if np.array_equal(T,U): return [int(T[p]) for p in CW(range(n),t)]
        T=U

def autos(K):
    G=nx.Graph()
    G.add_nodes_from(range(len(K)))
    G.add_edges_from((i,j) for i,z in enumerate(K) for j in bits(z) if i<j)
    return [tuple(1<<p[i] for i in G) for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]

catalog=[
 (3602,2437,1610,3348,809,3280,2852,1826,218,213,173,107),
 (3618,2437,1802,3220,2856,1425,3968,618,118,213,109,91)]
end=time.monotonic()+272
for f,K in enumerate(catalog):
    Z=Counter(); profiles=Counter(); shapes=Counter(); perms=autos(K)
    valid=attachments(K,False); seen=set(); status="EXHAUSTED"
    assert not paths(K,6,True)
    cases=[]
    for m in bits(valid):
        if not m or m.bit_count()>6 or m in seen: continue
        orb={sum(p[i] for i in bits(m)) for p in perms}
        seen.update(orb); cases.append((m,len(orb)))
    for m,weight in cases:
        if time.monotonic()>end: status="PARTIAL"; break
        Z["r_orbits"]+=1; Z["r_masks"]+=weight
        R=extend(K,m); F=8191; W=attachments(R,True)
        good=[]
        for s in bits(W):
            if not s or s&m or s.bit_count()>5: continue
            # Every kernel vertex has degree five before any attachment:
            # no two added vertices may share a kernel neighbor.
            if s&4096 and m.bit_count()==6: continue
            S=extend(R,s)
            if guard(S,F&~s): continue
            if any(guard(S,F&~(S[i]|1<<i)) for i in range(13)): continue
            Z["individual_tables"]+=1
            if all(game(S,2,F)): good.append(s)
        @lru_cache(None)
        def pair(s,t):
            # Neither global edges at other connectors nor paths through them
            # affect these necessary induced-subgraph tests.
            ans=0
            for e in (0,1):
                S=extend(extend(R,s),t|(e<<13))
                A=extend(S,(1<<13)|(1<<14))
                if paths(A,6,True): continue
                if all(game(S,2,F)): ans|=1<<e
            return ans
        def pack(start,chosen,used,rd):
            if len(chosen)==6:
                yield chosen
                return
            for j in range(start,len(good)):
                s=good[j]; k=s&4095
                if used&k or rd+(s>>12)>6: continue
                if all(pair(a,s) for a in chosen):
                    yield from pack(j if not k else j+1,chosen+(s,),used|k,rd+(s>>12))
        num=0
        for ss in pack(0,(),0,m.bit_count()):
            num+=1; Z["six_connector_multisets"]+=1
            A=R
            for s in ss: A=extend(A,s)
            A=extend(A,sum(1<<v for v in range(13,19)))
            pairs=list(C(range(6),2))
            def finish(j,A):
                if j==len(pairs):
                    Z["P6_free_completions"]+=1
                    full=(1<<20)-1
                    if any(guard(A,full&~(A[a]|A[b]|1<<a|1<<b)) for a,b in C(range(20),2)):
                        Z["guard_win"]+=1; return
                    hist=[len(paths(A,k)) for k in range(2,7)]
                    assert hist[-1]==0
                    if not hist[-2]: return
                    T=game(A,3,full); Z["three_cop_tables"]+=1
                    if all(T):
                        print("COUNTEREXAMPLE",A,"P2..P6",hist,"T",T,flush=True)
                        raise SystemExit
                    return
                i,l=pairs[j]; a,b=13+i,13+l
                mask=pair(ss[i],ss[l])
                for e in bits(mask):
                    B=list(A)
                    if e:
                        if max(B[a].bit_count(),B[b].bit_count())>=6: continue
                        B[a]|=1<<b; B[b]|=1<<a
                    if j==len(pairs)-1 and paths(B,6,True): continue
                    finish(j+1,B)
            finish(0,A)
        profiles[(len(good),bool(num))]+=1
        fold=any(not m&~(K[w]|1<<w) for w in range(12))
        shapes[(fold,bool(num))]+=weight
    print("kernel",f,status,"automorphisms",len(perms),"r orbits available",len(cases),
          "counts",dict(Z),"r mask counts (foldable,six pack)",dict(shapes),
          "orbit counts (resistant single traces,six pack)",dict(profiles),flush=True)
```
