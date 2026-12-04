```python
from itertools import combinations, permutations
from collections import Counter
import networkx as nx

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def base():
    G=[0]*13
    def edge(a,b):
        G[a]|=1<<b
        G[b]|=1<<a
    for a,b in combinations(range(9),2):
        if a//3==b//3 or a%3==b%3: edge(a,b)
    for i,m in enumerate((161,266,84),10):
        edge(9,i)
        for j in bits(m): edge(i,j)
    for a,b in combinations(range(10,13),2): edge(a,b)
    return G

def tables(k):
    E=list(combinations(range(k),2)); D={}
    for p in permutations(range(6)):
        if p[0]>p[-1]: continue
        def adj(i,j): return abs(p[i]-p[j])==1
        z=sum(1<<l for l,(i,j) in enumerate(E) if adj(i,j))
        a=sum(1<<i for i in range(k) if adj(i,k))
        item=a if k==5 else (a,sum(1<<i for i in range(k) if adj(i,k+1)),int(adj(k,k+1)))
        D.setdefault(z,set()).add(item)
    return E,D

T5,T4=tables(5),tables(4)
def rules(G,k,tab):
    E,D=tab
    for c in combinations(range(len(G)),k):
        key=sum(1<<j for j,(a,b) in enumerate(E) if G[c[a]]>>c[b]&1)
        if key in D:
            lift=[sum(1<<c[j] for j in bits(s)) for s in range(1<<k)]
            yield sum(1<<j for j in c),(
                {lift[s] for s in D[key]} if k==5 else
                {(lift[a],lift[b],e) for a,b,e in D[key]})

def build(G):
    n=len(G); F=(1<<n)-1
    r5=list(rules(G,5,T5))
    M=[m for m in range(1,F+1) if m&8191 and not any((t&m) in v for t,v in r5)]
    U=(1<<(n+len(M)))-1
    N=[m|1<<i for i,m in enumerate(G)]
    R=N[:]+[(U^F)|m for m in M]
    for i,m in enumerate(M,n):
        for v in bits(m): R[v]|=1<<i
    other=[U^F for m in M]
    for t,bad in rules(G,4,T4):
        groups={}
        for i,m in enumerate(M,n):
            v=m&t
            groups[v]=groups.get(v,0)|1<<i
        for a,b,e in bad:
            block=groups.get(b,0)
            if block:
                for i in bits(groups.get(a,0)):
                    if e: R[i]&=~block
                    else: other[i-n]&=~block
    compat=[R[i]|other[i-n]|F for i in range(n,len(R))]
    role=nx.Graph()
    for off in (0,n): role.add_edges_from(combinations(range(off,n+off),2))
    role.add_edges_from((i,n+j) for i,m in enumerate(G) for j in bits(m))
    ab=[]
    for c in nx.find_cliques(role):
        A=sum(1<<v for v in c if v<n)
        B=sum(1<<(v-n) for v in c if v>=n)
        if not 0<A<B: continue
        dom=0
        for v in bits(A|B): dom|=R[v]
        if dom&F!=F: continue
        ts=tuple(sorted({U&~(R[a]|R[b]) for a in bits(A) for b in bits(B)},key=int.bit_count))
        ab.append((A,B,dom,ts))
    return M,N,R,U,ab,compat

G=base(); n=len(G); F=(1<<n)-1
M,N,R,U,ab,compat=build(G)
idx={m:i+n for i,m in enumerate(M)}
g=nx.Graph()
g.add_edges_from((i,j) for i,m in enumerate(G) for j in bits(m))
group=list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
def perm(m,p): return sum(1<<p[i] for i in bits(m))
orbit={m:min(perm(m,p) for p in group) for m in M}
orbits={m:sum(1<<idx[s] for s in M if orbit[s]==m) for m in set(orbit.values())}
memo={0:0}
def reach(m):
    if m not in memo:
        if m.bit_count()<20:
            u=0
            for i in bits(m): u|=R[i]
        else:
            u=sum(1<<i for i,row in enumerate(R) if row&m)
        memo[m]=u
    return memo[m]

def fixed(typ,placement):
    A,B,dom,ts=placement
    Q=(typ&dom)&~(A|B)
    S=[Q&~R[i] for i in range(n)]
    while True:
        ok=[]
        for sy in S:
            u=Q
            for t in ts:
                u &= reach(t&sy)
                if not u: break
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]):
                s &= ok[y]
                if not s: break
            T.append(s)
        if T==S: break
        S=T
    return {s&t for s in S for t in ts}

# If one fixed-point row contains only optional types, deleting these
# types and those not dominated by A+B gives a certified winning branch.
# A counterexample must realize at least one type in their union.
def certificate(univ,bc):
    A,B,dom,ts=bc
    rows=fixed(univ,bc)
    ext=[s for s in rows if not s&F]
    if not ext: return None
    def score(m):
        exc=m|(univ&~dom)
        orbs={orbit[M[i-n]] for i in bits(exc)}
        return len(orbs),exc.bit_count()
    row=min(ext,key=score)
    exc=row|(univ&~dom)
    return score(row),sorted({orbit[M[i-n]] for i in bits(exc)}),exc,A,B

seen=set(); reps=[]
for bc in ab:
    A,B=bc[:2]
    if (A,B) in seen: continue
    seen.update(tuple(sorted((perm(A,p),perm(B,p)))) for p in group)
    reps.append(bc)
def certs(univ):
    return sorted(z for bc in reps if (z:=certificate(univ,bc)) is not None)

C=certs(U)
print('triple-edge rook core, nonzero types',len(M),'maximal dominating core bicliques',
      len(ab),'orbits',len(reps),'best deletion certificates (orbit count,type count; representative masks; biclique)',
      [(s,o,tuple(bits(a)),tuple(bits(b))) for s,o,_,a,b in C[:5]],flush=True)
if C:
    s,opts,exc,A,B=C[0]
    print('best actual exceptional masks',[M[i-n] for i in bits(exc)],flush=True)

# Condition the guards' choice on the graph, not on future play.
# Starting with the isolated core, greedily add entire footprint orbits
# so long as at least one previously available core biclique still wins.
def winning(univ):
    for bc in reps:
        if not univ&~bc[2] and 0 in fixed(univ,bc): return bc[:2]
    return None

order=sorted(orbits,key=lambda m:(orbits[m].bit_count(),-m.bit_count(),m))
u=U
if C:
    for m in C[0][1]: u&=~orbits[m]
else:
    u=F
assert winning(u) is not None
for m in order:
    if orbits[m]&u: continue
    if winning(u|orbits[m]) is not None: u|=orbits[m]
missing=[m for m in order if not u&orbits[m]]
print('certified hit list modulo Aut(core)',missing,'orbit sizes',
      [orbits[m].bit_count() for m in missing],'domain size',u.bit_count()-n,
      'winning sides',[tuple(bits(s)) for s in winning(u)],flush=True)

# Pin each of the first few mandatory alternatives as an actual additional
# cop vertex. Recompute all one- and two-vertex constraints on the 14-core.
# Extensions are still required to be dominated by the original 13-core.
def pinned(m):
    H=[s|((1<<13) if m>>i&1 else 0) for i,s in enumerate(G)]+[m]
    P,nn,rr,total,choices,compat2=build(H)
    cache={0:0}
    def rrch(w):
        if w not in cache:
            if w.bit_count()<20:
                o=0
                for j in bits(w): o|=rr[j]
            else: o=sum(1<<j for j,t in enumerate(rr) if t&w)
            cache[w]=o
        return cache[w]
    winners=[]
    for A,B,dom,ts in choices:
        if dom!=total: continue
        Q=total&~(A|B)
        S=[Q&~rr[i] for i in range(14)]
        depth=0
        while not any(not s&t for s in S for t in ts):
            ok=[]
            for sy in S:
                z=Q
                for t in ts:
                    z &= rrch(sy&t)
                    if not z: break
                ok.append(z)
            T=[]
            for x,s in enumerate(S):
                for y in bits(nn[x]): s&=ok[y]
                T.append(s)
            if T==S: break
            S=T; depth+=1
        else: winners.append((depth,tuple(bits(A)),tuple(bits(B))))
    print('pinned',m,'14-core type count',len(P),'robustly dominating bicliques',
          sum(dom==total for _,_,dom,_ in choices),'winning count',len(winners),
          'fastest',min(winners,default=None),flush=True)

for m in missing[:10]:
    pinned(m)
```
