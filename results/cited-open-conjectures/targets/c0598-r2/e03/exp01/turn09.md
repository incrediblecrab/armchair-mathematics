```python
from itertools import combinations as C, product
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Necessary local SAT test for the unrestricted, fold-free search, with
# maximum degree d. Test whole orders at once using the C6 plus a hole
# missed by opposite guards. No bound on the number of exterior vertices
# is assumed. The previous complete residual search through 11 gives
# |G| >= d+13: a maximum-degree guard must leave a component of size >=12.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [a|(((t>>i)&1)<<n) for i,a in enumerate(A)]+[t|(1<<n)]

def has_path(A):
    def dfs(v,left,avail):
        if not left:
            return True
        return any(dfs(w,left-1,avail&~A[v]&~(1<<w)) for w in bits(avail&A[v]))
    full=(1<<len(A))-1
    return any(dfs(v,5,full^(1<<v)) for v in range(len(A)))

def longest_from_last(A):
    def dfs(v,avail):
        return 1+max((dfs(w,avail&~A[v]&~(1<<w)) for w in bits(avail&A[v])),default=0)
    return dfs(len(A)-1,(1<<(len(A)-1))-1)

def crosscore(h,word):
    B=ring(6)+[a<<6 for a in ring(h)]
    for j,t in enumerate(word,6):
        B[j]|=t
        for i in bits(t):
            B[i]|=1<<j
    return B

def actions(h,keep):
    return [tuple((f+s*i)%h for i in range(h)) for f in (range(0,6,3) if keep else range(h))
            for s in (-1,1)]

def maps(h,keep):
    return [[sum(1<<p[i] for i in bits(t)) for t in range(1<<h)]
            for p in actions(h,keep)]

def cores(d,h):
    left=maps(6,True)
    right=actions(h,False)
    cols=[m for m in range(64) if not m&9 and m.bit_count()<=d-2
          and not has_path(attach(ring(6),m))]
    seen=set()
    for word in product(cols,repeat=h):
        if not any(word) or word in seen:
            continue
        if any(sum((t>>i)&1 for t in word)>d-2 for i in (1,2,4,5)):
            continue
        orbit={tuple(f[word[p[j]]] for j in range(h)) for f in left for p in right}
        seen.update(orbit)
        A=crosscore(h,word)
        if not has_path(A):
            yield "cross",word,A
    # If the two holes are anticomplete, join them by a shortest path.
    # Its length is 2..4 since every geodesic is induced. Only the
    # first/last internal vertices may see the corresponding hole.
    base=crosscore(h,(0,)*h)
    right=maps(h,False)
    L=[t for t in range(1,64) if t==min(f[t] for f in left)]
    R=[t for t in range(1,1<<h) if t==min(f[t] for f in right)]
    for k,t,u in product((1,2,3),L,R):
        if k==1:
            if t.bit_count()+u.bit_count()>d:
                continue
            A=attach(base,t|(u<<6))
        else:
            if 1+max(t.bit_count(),u.bit_count())>d:
                continue
            A=attach(base,t)
            for i in range(1,k):
                A=attach(A,(1<<(len(A)-1))|((u<<6) if i==k-1 else 0))
        if not has_path(A):
            yield "bridge"+str(k),(t,u),A

def test(K,d):
    n=len(K)
    V=range(n)
    full=(1<<n)-1
    cap=[d+1-a.bit_count() for a in K]
    assert min(cap)>=0
    folds=[(u,v) for u in V for v in V if u!=v and not (K[u]&~(1<<u)&~K[v])]
    if any(not cap[u] for u,v in folds):
        return "saturated fold",None
    # Enumerate exterior types at distance one. For each type T and
    # each descendant at tree distance l from its layer-one ancestor
    # x, the BFS parent path can extend an induced path starting at x
    # in K+x by l vertices, with no chords. Thus l <= 5-L(T).
    T=[]
    weight=[]
    for j in range(1,d+1):
        for vs in C([v for v in V if cap[v]],j):
            t=sum(1<<v for v in vs)
            A=attach(K,t)
            if has_path(A):
                continue
            L=longest_from_last(A)
            assert 2<=L<=5
            w=1+(d-j)*sum((d-1)**i for i in range(5-L))
            T.append(t)
            weight.append(w)
    if any(not any((t>>u&1) and not(t>>v&1) for t in T) for u,v in folds):
        return "inseparable fold",None
    target=max(0,d+13-n)
    top=0
    s=Minisat22()
    def new():
        nonlocal top
        top+=1
        return top
    def card(ls,k,lower=False):
        nonlocal top
        if (lower and k<=0) or (not lower and k>=len(ls)):
            return
        if (lower and k>len(ls)) or (not lower and k<0):
            s.add_clause([])
            return
        meth=CardEnc.atleast if lower else CardEnc.atmost
        enc=meth(lits=ls,bound=k,top_id=top,encoding=EncType.seqcounter)
        top=max(top,enc.nv)
        s.append_formula(enc.clauses)
    copies=[]
    try:
        for i,t in enumerate(T):
            z=[new() for _ in range(min(cap[v] for v in bits(t)))]
            for a,b in zip(z,z[1:]):
                s.add_clause([-b,a])
            copies.append(z)
        for v in V:
            card([x for t,z in zip(T,copies) if t>>v&1 for x in z],cap[v])
        for u,v in folds:
            s.add_clause([z[0] for t,z in zip(T,copies) if t>>u&1 and not(t>>v&1)])
        weighted=[]
        for w,z in zip(weight,copies):
            for x in z:
                for _ in range(min(w,target)):
                    a=new()
                    s.add_clause([-a,x])
                    weighted.append(a)
        card(weighted,target,True)
        if not s.solve():
            return "degree/fold/size packing",None
        # Lazily require the first-layer graph to exist exactly, not
        # merely that the types fit the incidence budget. Forbid each
        # unrealizable submultiset, conditionally, in the master SAT.
        while True:
            M=set(l for l in s.get_model() if l>0)
            selected=[(i,x) for i,z in enumerate(copies) for x in z if x in M]
            ids=[p[0] for p in selected]
            b=Minisat22()
            edge={}
            ztop=0
            for i,j in C(range(len(ids)),2):
                ztop+=1
                edge[i,j]=ztop
            for i,tidx in enumerate(ids):
                lim=d-T[tidx].bit_count()
                ls=[e for ij,e in edge.items() if i in ij]
                if lim<len(ls):
                    enc=CardEnc.atmost(lits=ls,bound=lim,top_id=ztop,encoding=EncType.seqcounter)
                    ztop=max(ztop,enc.nv)
                    b.append_formula(enc.clauses)
            # Charge mandatory first-layer neighbors against the BFS
            # child budget as well. If a realization fails only this
            # size test, adding MORE types can repair it; in that case
            # block only this exact profile in the master.
            real=False
            try:
                while b.solve():
                    bm=set(l for l in (b.get_model() or []) if l>0)
                    B=K[:]
                    for i,tidx in enumerate(ids):
                        t=T[tidx]
                        for j in range(i):
                            if edge[j,i] in bm:
                                t|=1<<(n+j)
                        B=attach(B,t)
                    def path(p,m):
                        if len(p)==6:
                            return p
                        v=p[-1]
                        for w in bits(m&B[v]):
                            q=path(p+(w,),m&~B[v]&~(1<<w))
                            if q:
                                return q
                        return None
                    p=next((q for u in range(len(B)) if
                            (q:=path((u,),((1<<len(B))-1)^(1<<u)))),None)
                    if p:
                        b.add_clause([(-1 if j==i+1 else 1)*edge[tuple(sorted((p[i]-n,p[j]-n)))]
                                      for i,j in C(range(6),2) if min(p[i],p[j])>=n])
                        continue
                    real=True
                    bound=len(B)
                    for i,tidx in enumerate(ids):
                        L=longest_from_last(attach(K,T[tidx]))
                        bound+=(d+1-B[n+i].bit_count())*sum((d-1)**q for q in range(5-L))
                    if bound>=d+13:
                        return "survives", (len(K),len(B),bound)
                    b.add_clause([-e if e in bm else e for e in edge.values()])
            finally:
                b.delete()
            if real:
                s.add_clause([-x if x in M else x for z in copies for x in z])
            else:
                s.add_clause([-x for i,x in selected])
            if not s.solve():
                return "first-layer realization/size",None
    finally:
        s.delete()

start=monotonic()
for d in (3,4):
    total=Counter()
    for h in (4,5,6):
        hist=Counter()
        survivors=[]
        for kind,word,A in cores(d,h):
            k,data=test(A,d)
            hist[kind,k]+=1
            if data:
                survivors.append((kind,word,data))
        total.update(hist)
        print("maximum degree",d,"missed hole",h,"core counts",dict(hist),
              "surviving cores (kind, attachment masks, core/layer/size bound)",survivors,
              "elapsed",round(monotonic()-start,1),flush=True)
    print("degree",d,"cores total",sum(total.values()),
          "surviving",sum(v for (kind,k),v in total.items() if k=="survives"),flush=True)
```
