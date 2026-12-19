```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def attach(H,S):
    n=len(H)
    return tuple(a|(((S>>i)&1)<<n) for i,a in enumerate(H))+(S,)

def graph(H):
    g=nx.empty_graph(len(H))
    g.add_edges_from((i,j) for i,a in enumerate(H) for j in bits(a) if i<j)
    return g

def rules(H):
    L=[[] for _ in range(7)]
    def walk(v,a,w,blocked,k):
        closed=blocked|H[v]|(1<<v)
        L[k].append((a,w^a,w,closed))
        if k<6:
            for t in bits(H[v]&~blocked):
                walk(t,a,w|(1<<t),closed,k+1)
    for i in range(len(H)):
        walk(i,1<<i,1<<i,0,1)
    assert not L[6]
    bad6={(a,b) for a,b,_,_ in L[5]}
    for i,j in [(1,4),(2,3)]:
        for a,b,_,closed in L[i]:
            for c,d,w,_ in L[j]:
                if not closed&w:
                    bad6.add((a|c,b|d))
    return {(a,b) for a,b,_,_ in L[4]},bad6

def allowed(n,constraints):
    N=1<<n
    table=(1<<N)-1
    yes=[(table//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    good=table^1
    for inc,exc in constraints:
        bad=table
        for i in bits(inc):
            bad &= yes[i]
        for j in bits(exc):
            bad &= table^yes[j]
        good &= ~bad
    return set(map(int,np.flatnonzero(np.unpackbits(
        np.frombuffer(good.to_bytes((N+7)//8,"little"),dtype=np.uint8),
        bitorder="little")[:N])))

def subset_census(H,k,root=None):
    # Independent of path extension: induced degrees plus connectivity.
    total=0
    for T in combinations(range(len(H)),k):
        if root is not None and root not in T:
            continue
        W=sum(1<<i for i in T)
        if root is not None and (W&H[root]).bit_count()!=1:
            continue
        if sorted((W&H[i]).bit_count() for i in T)!=[1,1]+[2]*(k-2):
            continue
        seen=1<<T[0]
        while True:
            new=seen
            for i in bits(seen):
                new |= W&H[i]
            if new==seen:
                break
            seen=new
        total+=int(seen==W)
    return total

def haspath(H,k):
    def dfs(v,blocked,d):
        return d==1 or any(dfs(j,blocked|H[v]|(1<<v),d-1)
                           for j in bits(H[v]&~blocked))
    return any(dfs(i,0,k) for i in range(len(H)))

def game(H,k,nr):
    n=len(H)
    F=(1<<nr)-1
    cl=[a|(1<<i) for i,a in enumerate(H)]
    lists=[list(bits(a)) for a in cl]
    D=max(map(len,lists))
    nb=np.array([v+[v[0]]*(D-len(v)) for v in lists],dtype=np.intp)
    tabs=[]
    for h in range(0,nr,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z
            j=h+b.bit_length()-1
            tab[z]=tab[z^b]|(cl[j]&F if j<nr else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    safe=np.full((n,)*k,F,dtype=np.uint32)
    for i in range(k):
        dims=[1]*k
        dims[i]=n
        safe &= ~np.asarray(cl,dtype=np.uint32).reshape(dims)
    E=safe.copy()
    hist=[]
    while True:
        hist.append(sum(int(z).bit_count() for z in E.flat))
        reply=np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E>>(8*h))&255]
        for j in range(k):
            reply=np.bitwise_and.reduce(np.take(reply,nb,axis=j),axis=j+1)
        new=safe&reply
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return hist
        E=new

def independent(H,k,nr):
    # Explicit alternating AND/OR game on unordered cop multisets.
    n=len(H)
    cl=[a|(1<<i) for i,a in enumerate(H)]
    R=[tuple(j for j in bits(cl[i]) if j<nr) for i in range(nr)]
    cs=list(combinations_with_replacement(range(n),k))
    ids={C:i for i,C in enumerate(cs)}
    moves=[{ids[tuple(sorted(D))] for D in product(*(bits(cl[i]) for i in C))}
           for C in cs]
    safe=[{r for r in range(nr) if all(not cl[i]>>r&1 for i in C)} for C in cs]
    E=safe
    hist=[]
    while True:
        hist.append(sum(map(len,E)))
        reply=[{r for r in range(nr) if any(s in e for s in R[r])} for e in E]
        new=[{r for r in e if all(r in reply[j] for j in moves[i])}
             for i,e in enumerate(E)]
        if new==E:
            return hist, sum(map(bool,E)), len(cs)
        E=new

def dominates3(H):
    cl=[z|(1<<i) for i,z in enumerate(H)]
    U=(1<<len(H))-1
    return any(a|b|c==U for a,b,c in combinations(cl,3))

def act(S,p):
    return sum(1<<p[i] for i in bits(S))

pairs=list(combinations(range(5),2))
P=tuple(sum(1<<j for j,w in enumerate(pairs) if not set(v)&set(w))
        for v in pairs)
def kgcore(indices):
    H=P
    for i in indices:
        H=attach(H,sum(1<<j for j,w in enumerate(pairs) if i not in w))
    return H

K=kgcore([4,3,2,1])
T=15<<10
J=attach(K,T)
J2=attach(J,T|(1<<14))
for H,nr in [(J,14),(J2,15)]:
    g=graph(H)
    assert nx.is_connected(g) and nx.is_connected(g.subgraph(range(nr)))
    print("original witness graph6",nx.to_graph6_bytes(g,header=False).strip().decode(),
          "induced P6 subsets in K,J and induced P5 subsets ending at x",
          (subset_census(tuple(z&((1<<nr)-1) for z in H[:nr]),6),
           subset_census(H,6),subset_census(H,5,nr)),flush=True)
    for k,r in [(2,nr),(2,len(H)),(3,len(H))]:
        a=game(H,k,r)
        b,win,op=independent(H,k,r)
        assert bool(a[-1])==bool(b[-1]) and win==(op if b[-1] else 0)
        print("k, robber vertices",k,r,"ordered/unordered histories",a,b,
              "openings with escape / all",win,op,flush=True)

for name,H in [("four rows",K),("four rows plus old root",J),
               ("five rows = KG(6,2)",kgcore([4,3,2,1,0]))]:
    n=len(H)
    g=graph(H)
    perms=[tuple(p[i] for i in range(n))
           for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    R,F=rules(H)
    root=allowed(n,R)
    free=allowed(n,F)
    seen=set()
    resistant=set()
    stats=Counter()
    reps=[]
    cl=[a|(1<<i) for i,a in enumerate(H)]
    for S in sorted(root):
        if S in seen:
            continue
        O={act(S,p) for p in perms}
        seen.update(O)
        assert O<=root
        ok=S in free
        immediate=any(a|S==(1<<n)-1 for a in cl)
        e=0 if immediate else game(attach(H,S),2,n)[-1]
        stats[(ok,bool(e),"orbits")]+=1
        stats[(ok,bool(e),"labeled")]+=len(O)
        if e and ok:
            resistant.update(O)
            reps.append((S,len(O),e))
    print(name,"Aut",len(perms),"root census (P6-free,evades)",dict(stats),
          "evasive P6-free representatives (mask,orbit,ordered states)",reps,flush=True)

    # v has no neighbor in K; distinct neighbors x,y of v may have
    # identical traces, and xy may independently be present or absent.
    out=Counter()
    seen_pairs=set()
    for S,T1 in combinations_with_replacement(sorted(resistant),2):
        if (S,T1) in seen_pairs:
            continue
        O={tuple(sorted((act(S,p),act(T1,p)))) for p in perms}
        seen_pairs.update(O)
        for edge in (0,1):
            A=attach(attach(attach(H,S),T1|(edge<<n)),3<<n)
            if haspath(A,6):
                status="has P6"
            elif dominates3(A):
                status="dominating triple"
            elif not game(A,3,len(A))[-1]:
                status="dynamic three-cop win"
            else:
                q=subset_census(A,6)
                h,num,den=independent(A,3,len(A))
                assert q==0 and h[-1] and num==den
                print("UNRESTRICTED CERTIFICATE",name,S,T1,edge,
                      "graph6",nx.to_graph6_bytes(graph(A),header=False).strip().decode(),
                      "P6 subsets",q,"unordered evasion history",h,
                      "evasive openings",num,den,flush=True)
                status="certified three-cop evasion"
            out[status,"orbits"]+=1
            out[status,"labeled unordered trace pairs"]+=len(O)
    print(name,"two-neighbor completions",dict(out),flush=True)
```
