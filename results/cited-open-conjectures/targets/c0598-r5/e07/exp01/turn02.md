```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter, defaultdict

# First isolate the obstruction when the entire dominating biclique has four
# vertices. Opening on three of them forces the robber to be private to the
# fourth. Changing the omitted vertex forces a real step to a different
# private class. These robber witnesses are independent of any marked hole.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(G,m):
    return tuple(x | (((m>>i)&1)<<len(G)) for i,x in enumerate(G))+(m,)

def graph(n,edges):
    A=[0]*n
    for i,j in edges:
        A[i]|=1<<j
        A[j]|=1<<i
    return tuple(A)

pairs=list(combinations(range(5),2))
forbid=defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    E={tuple(sorted(e)) for e in zip(p,p[1:])}
    code=sum((e in E)<<j for j,e in enumerate(pairs))
    forbid[code].add(sum(((i,5) in E)<<i for i in range(5)))

@lru_cache(None)
def projections(n):
    return [(s,tuple((s[i],1<<s[j],1<<k) for k,(i,j) in enumerate(pairs)))
            for s in combinations(range(n),5)]

@lru_cache(None)
def banned(n,s,code):
    masks=[sum((1<<s[i]) for i in bits(m)) for m in forbid[code]]
    free=((1<<n)-1)^sum(1<<x for x in s)
    z=0
    f=free
    while True:
        for m in masks: z |= 1<<(m|f)
        if not f: break
        f=(f-1)&free
    return z

def extensions(G):
    n=len(G)
    A=(1<<(1<<n))-1
    for s,proj in projections(n):
        c=sum(w for i,b,w in proj if G[i]&b)
        if c in forbid: A &= ~banned(n,s,c)
    return A

def private_game(G):
    n=len(G)
    # A modeled robber is either a named vertex or its exact incidence to
    # every named vertex. Distinct outside vertices of the same type can be
    # represented by a pass. Four named Q vertices must dominate every type.
    masks=tuple(m for m in bits(extensions(G)) if m&15)
    idx={m:n+i for i,m in enumerate(masks)}
    R=[(1<<i)|x for i,x in enumerate(G)]+[1<<idx[m]|m for m in masks]
    for m in masks:
        t=idx[m]
        for j in bits(m): R[j]|=1<<t
        joint=extensions(add(G,m))>>(1<<n)
        for u in masks:
            if joint>>u&1: R[t]|=1<<idx[u]
    assert all(R[j]>>i&1 for i,B in enumerate(R) for j in bits(B))
    C=list(combinations_with_replacement(range(n),3))
    ci={c:i for i,c in enumerate(C)}
    cn=[tuple(bits(row|(1<<i))) for i,row in enumerate(G)]
    moves=[tuple({ci[tuple(sorted(d))] for d in product(*(cn[j] for j in c))}) for c in C]
    allR=(1<<len(R))-1
    T=[allR&~(R[x]|R[y]|R[z]) for x,y,z in C]
    req=[(ci[tuple(j for j in range(4) if j!=i)],4+i) for i in range(4)]
    assert all(T[c]>>v&1 for c,v in req)
    death=[None]*4
    depth=0
    @lru_cache(None)
    def reach(B):
        x=0
        for j in bits(B):
            x|=R[j]
            if x==allR: break
        return x
    while True:
        U=[]
        N=[reach(B) for B in T]
        for i,B in enumerate(T):
            for d in moves[i]:
                B &= N[d]
                if not B: break
            U.append(B)
        if U==T: break
        depth+=1
        for i,(c,v) in enumerate(req):
            if death[i] is None and not (U[c]>>v&1): death[i]=depth
        T=U
    return death, sum(x.bit_count() for x in T), len(masks)

def code(G,p):
    return sum(((G[p[i]]>>p[j])&1)<<k for k,(i,j) in enumerate(combinations(range(4),2)))
def biclique(G):
    return any(all(G[i]>>j&1 for i in bits(A) for j in bits(15^A))
               for A in range(1,15))

Qe=list(combinations(range(4),2))
P=list(permutations(range(4)))
stats=defaultdict(Counter)
surv=defaultdict(list)
for z in range(64):
    Q=graph(4,[e for j,e in enumerate(Qe) if z>>j&1])
    if not biclique(Q) or z!=min(code(Q,p) for p in P if p[0]==0): continue
    qcanon=min(code(Q,p) for p in P)
    autos=[p for p in P if p[0]==0 and code(Q,p)==z]
    for t in range(8):
        F=graph(4,[(0,i) for i in (1,2,3)]+
                [e for j,e in enumerate(combinations((1,2,3),2)) if t>>j&1])
        if code(F,(0,1,2,3))!=min(code(F,p) for p in autos): continue
        G=Q
        for i in range(4):
            m=(1<<i)|((F[i]&((1<<i)-1))<<4)
            if not (extensions(G)>>m&1): break
            G=add(G,m)
        else:
            death,states,types=private_game(G)
            first=min((d for d in death if d is not None),default=0)
            stats[qcanon]['T'+str(first) if first else 'survives']+=1
            if not first: surv[qcanon].append((z,t,states,types))
            continue
        stats[qcanon]['induced P6']+=1
for q in sorted(stats):
    print("Q-edge mask",q,"private stars by elimination",dict(stats[q]),
          "survivors (rooted Q mask, leaf-edge mask, fixed states, outside types)",
          surv[q],flush=True)
```
