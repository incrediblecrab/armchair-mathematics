```python
from collections import Counter
from itertools import combinations
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def masks(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def pcounts(H, starts=None):
    counts=[0]*6
    def dfs(v,blocked,d):
        counts[d-1]+=1
        if d<6:
            for j in bits(H[v]&~blocked):
                dfs(j,blocked|H[v]|(1<<v),d+1)
    for i in range(len(H)) if starts is None else starts:
        dfs(i,0,1)
    return counts

def rowtypes(H):
    n=len(H)
    U=(1<<n)-1
    # Reading x-s-a-b-c from the root, a,b,c must all be in D.
    # A row A=N_D(s) is invalid iff some a-b-c in D meets A just at a.
    triples={(1<<i,(1<<j)|(1<<k)) for i in range(n) for j in bits(H[i])
             for k in bits(H[j]&~(H[i]|(1<<i)))}
    return [A for A in range(1,U+1) if all(not A&a or A&t for a,t in triples)]

def game(C,R,near):
    # Cop and robber coordinate sets can differ. near[i] is the set
    # of robber labels on which cop i is credited with immediate capture.
    nr=len(R)
    F=(1<<nr)-1
    assert nr<=63
    c=np.array(near,dtype=np.uint64)
    safe=np.uint64(F)&~(c[:,None]|c[None,:])
    lists=[list(bits(a|(1<<i))) for i,a in enumerate(C)]
    width=max(map(len,lists))
    nb=np.array([v+[v[0]]*(width-len(v)) for v in lists],dtype=np.intp)
    tabs=[]
    for h in range(0,nr,8):
        t=[0]*256
        for z in range(1,256):
            b=z&-z
            j=h+b.bit_length()-1
            t[z]=t[z^b]|(R[j]|(1<<j) if j<nr else 0)
        tabs.append(np.array(t,dtype=np.uint64))
    E=safe.copy()
    hist=[]
    while True:
        hist.append(sum(int(z).bit_count() for z in E.flat))
        reply=np.zeros_like(E)
        for h,t in enumerate(tabs):
            reply |= t[(E>>(8*h))&255]
        one=np.bitwise_and.reduce(reply[nb],axis=1)
        new=safe&np.bitwise_and.reduce(one.T[nb],axis=1).T
        if np.array_equal(new,E):
            assert not E.any() or np.all(E)
            return hist
        E=new

def frontier(H, rows, available, possible, extra_empty=True):
    # K consists of D and a boundary S=N(x). Each boundary vertex has a
    # row N_D(s); allow arbitrary multiplicities and arbitrary S-S edges.
    # Give the robber every S-S edge but give the cops none. A cop uses
    # just one representative of each guaranteed nonempty row type.
    # No capture credit in one's own boundary type (there may be twins).
    n=len(H)
    T=[rows[i] for i in bits(available)]
    P=[rows[i] for i in bits(possible)]+([0] if extra_empty else [])
    assert available and not available&~possible
    q=len(T)
    x=n+q
    C=[a|sum(1<<(n+j) for j,s in enumerate(T) if s>>i&1)
       for i,a in enumerate(H)]+[a|(1<<x) for a in T]+[((1<<q)-1)<<n]
    B=((1<<len(P))-1)<<n
    R=[a|sum(1<<(n+j) for j,s in enumerate(P) if s>>i&1)
       for i,a in enumerate(H)]+[a|(B^(1<<(n+j))) for j,a in enumerate(P)]
    near=[R[i]|(1<<i) for i in range(n)]+T+[B]
    return game(C,R,near)

def exact(H,rows,edge_mask,empty=False):
    n=len(H)
    S=list(rows)+([0] if empty else [])
    m=n+len(S)
    J=[a|sum(1<<(n+j) for j,s in enumerate(S) if s>>i&1)
       for i,a in enumerate(H)]+[s|(1<<m) for s in S]+[((1<<len(S))-1)<<n]
    for h,(i,j) in enumerate(combinations(range(n,m),2)):
        if edge_mask>>h&1:
            J[i]|=1<<j
            J[j]|=1<<i
    K=[a&((1<<m)-1) for a in J[:m]]
    return tuple(J),tuple(K)

def audit(g,name):
    H=masks(g)
    n=len(H)
    U=(1<<n)-1
    pc=pcounts(H)
    assert not pc[-1]
    allrows=rowtypes(H)
    assert all(all(not H[i]&(U^A) for i in bits(U^A)) for A in allrows)
    minimal=[A for A in allrows if not any(B!=A and not B&~A for B in allrows)]
    autos=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    print(name,"D paths",pc,"all touching row types",len(allrows),
          "minimal by size",dict(Counter(a.bit_count() for a in minimal)),flush=True)
    templates=[("all minimal",minimal)]
    if len(minimal)>11:
        templates=[("size "+str(k),[a for a in minimal if a.bit_count()==k])
                   for k in sorted({a.bit_count() for a in minimal})]
    for label,rows in templates:
        p=len(rows)
        if p>12:
            print("skipped full powerset for",label,p,flush=True)
            continue
        perms=[]
        for f in autos:
            images=[sum(1<<f[i] for i in bits(a)) for a in rows]
            perms.append(tuple(1<<rows.index(b) for b in images))
        perms=list(set(perms))
        seen=set()
        cover=Counter()
        failures=[]
        worst=None
        for S in range(1,1<<p):
            if S in seen:
                continue
            I=list(bits(S))
            orbit={sum(f[i] for i in I) for f in perms}
            seen.update(orbit)
            h=frontier(H,rows,S,S)
            cover["hybrid evasive" if h[-1] else "uniform win","orbits"]+=1
            cover["hybrid evasive" if h[-1] else "uniform win","labeled"]+=len(orbit)
            if h[-1]:
                failures.append(S)
            elif worst is None or len(h)>len(worst[1]):
                worst=(S,h)
        assert len(seen)==(1<<p)-1
        print(name,label,"coverage",dict(cover),"hardest uniform win",worst,
              "unresolved histogram by number of types",
              dict(Counter(s.bit_count() for s in failures)),flush=True)
        # Test all actual edges for unresolved type-orbits of size <=4
        # on one representative per type, with or without an empty row.
        stats=Counter()
        for S in failures:
            I=list(bits(S))
            if len(I)>4:
                continue
            T=[rows[i] for i in I]
            for empty in (False,True):
                q=len(T)+empty
                for e in range(1<<(q*(q-1)//2)):
                    J,K=exact(H,T,e,empty)
                    if empty and not (K[-1] & ~((1<<n)-1)):
                        continue
                    if pcounts(K)[-1]:
                        stats["K has P6"]+=1
                        continue
                    m=len(K)
                    j6=pcounts(J)[-1]
                    assert not pcounts(J,[m])[4]
                    h=game(J,K,[a|(1<<i) for i,a in enumerate(J)])
                    stats[(bool(j6),bool(h[-1]))]+=1
                    if h[-1]:
                        print("ROOTED FAILURE",name,T,empty,e,"J paths",pcounts(J),
                              "root paths",pcounts(J,[m]),"exact evasion history",h,
                              flush=True)
        print(name,label,"actual completions of unresolved small types",dict(stats),flush=True)

for m in (5,6):
    audit(nx.cycle_graph(m),"cycle "+str(m))
v=list(combinations(range(5),2))
P=nx.empty_graph(len(v))
P.add_edges_from((i,j) for i,j in combinations(range(len(v)),2) if not set(v[i])&set(v[j]))
audit(P,"Petersen")
```
