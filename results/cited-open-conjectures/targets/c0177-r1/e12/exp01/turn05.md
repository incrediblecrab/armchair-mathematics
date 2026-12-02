```python
import itertools, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

residual = [
    ('O?BC`COSHOP@P?A?cG?@B',217),
    ('O?aK@CoSJ?@_OA?PA?OCB',371),
    ('O?IKB?oSGOOP@_OO?@O_B',446),
    ('O?bC`CoCGOCGP?AAg@??h',413),
    ('O@aGaCoQCGG@GG?O_A_CB',319),
]
R = (1,1,2,3)

def test(code, syndrome):
    G = nx.from_graph6_bytes(code.encode())
    n = len(G)
    E = [(u,v) for v in range(n) for u in range(v) if G.has_edge(u,v)]
    m = len(E)
    parent = list(range(n))
    def root(i):
        while parent[i] != i: i=parent[i]
        return i
    # In the canonical DIRECT-edge vector, only chords can have a 1.
    direct0=[]
    k=0
    for u,v in E:
        if root(u)!=root(v):
            parent[root(u)] = root(v)
            direct0.append(0)
        else:
            direct0.append((syndrome>>k)&1)
            k+=1
    assert (n,m,k)==(16,24,9)
    # All and only choices with this syndrome: add each cut once,
    # fixing the switch bit of vertex 0 to zero.
    N=1<<(n-1)
    ALL=(1<<N)-1
    switch=[0]
    for v in range(1,n):
        b=1<<(v-1)
        switch.append((ALL//((1<<(2*b))-1))*(((1<<b)-1)<<b))
    selected=[(switch[u]^switch[v]) ^ (0 if d else ALL)
              for (u,v),d in zip(E,direct0)]
    def bits(j):
        z=j<<1
        return [1^d^(((z>>u)^(z>>v))&1) for (u,v),d in zip(E,direct0)]

    # Conditional conflict clauses for exact distances in the selected graph.
    A=[[] for _ in range(n+m)]
    for i,(u,v) in enumerate(E,1):
        for a,b,g in ((u,v,-i),(u,n+i-1,i),(v,n+i-1,i)):
            A[a].append((b,g)); A[b].append((a,g))
    rules={}
    def add(a,c,b,d,t):
        if a>b: a,c,b,d=b,d,a,c
        rules.setdefault((a,c,b,d),set()).add(frozenset(t))
    for a in range(n+m):
        def walk(v,path,t):
            depth=len(path)-1
            if v>a:
                for c,r in enumerate(R):
                    if depth<=r: add(a,c,v,c,t)
            if depth<3:
                for b,g in A[v]:
                    if b not in path and -g not in t:
                        walk(b,path+(b,),t|{g})
        walk(a,(a,),frozenset())
    for i,(u,v) in enumerate(E,1):
        for a,b in itertools.permutations((u,v,n+i-1),2):
            add(a,2,b,3,(i,))
    def var(a,c): return m+1+4*a+c
    guard_masks={}
    def mask(t):
        if t not in guard_masks:
            z=ALL
            for g in t:
                z &= selected[g-1] if g>0 else ALL^selected[-g-1]
            guard_masks[t]=z
        return guard_masks[t]

    def verify(j,col):
        B=[[] for _ in A]
        sel=bits(j)
        for i,((u,v),s) in enumerate(zip(E,sel)):
            if s:
                x=n+i
                B[u].append(x); B[v].append(x); B[x]=[u,v]
                assert not {2,3}<={col[x],col[u],col[v]}
            else:
                B[u].append(v); B[v].append(u)
        for u,nb in enumerate(B):
            if not nb: continue
            c=col[u]
            if c<2:
                assert all(col[v]!=c for v in nb)
                continue
            seen={u}; front=[u]
            for _ in range(R[c]):
                following=[]
                for a in front:
                    for b in B[a]:
                        if b not in seen:
                            assert col[b]!=c
                            seen.add(b); following.append(b)
                front=following
        return sel

    remaining=ALL
    templates=0
    popcounts=Counter()
    example=None
    with Solver(name='g4') as lab:
        for a in range(n+m):
            q=[var(a,c) for c in range(4)]
            lab.add_clause(q)
            for x,y in itertools.combinations(q,2): lab.add_clause([-x,-y])
        groups=[]
        for (a,c,b,d),terms in sorted(rules.items()):
            conflict=0
            for t in terms:
                if any(s<t for s in terms): continue
                lab.add_clause([-g for g in sorted(t)]+[-var(a,c),-var(b,d)])
                conflict |= mask(t)
            if conflict: groups.append((a,c,b,d,conflict))
        while remaining:
            j=(remaining&-remaining).bit_length()-1
            s=bits(j)
            ass=[i if v else -i for i,v in enumerate(s,1)]
            if not lab.solve(assumptions=ass):
                return ("CANDIDATE",code,[e for e,b in zip(E,s) if b],templates)
            model=lab.get_model()
            col=[next(c for c in range(4) if model[var(a,c)-1]>0) for a in range(n+m)]
            for i,(u,v) in enumerate(E):
                if not s[i]:
                    col[n+i]=next(c for c in (0,1,2) if c not in (col[u],col[v]))
            invalid=0
            for a,c,b,d,conflict in groups:
                if col[a]==c and col[b]==d: invalid |= conflict
            covered=remaining & ~invalid
            assert (covered>>j)&1
            remaining^=covered
            templates+=1
            # Independently BFS-check the assigned witness on EVERY removed choice.
            while covered:
                z=covered&-covered; covered-=z
                jj=z.bit_length()-1
                sel=verify(jj,col)
                size=sum(sel); popcounts[size]+=1
                if example is None or size<example[0]:
                    example=(size,[e for e,b in zip(E,sel) if b],
                             ''.join('ABCD'[col[a]] for a in range(n+m)
                                     if a<n or sel[a-n]))
    assert sum(popcounts.values())==N
    return ("covered",N,templates,sorted(popcounts.items()),example)

for code,syndrome in residual:
    start=time.monotonic()
    ans=test(code,syndrome)
    print(repr(code),syndrome,ans,"seconds",round(time.monotonic()-start,2),flush=True)
    if ans[0]=='CANDIDATE': break
```
