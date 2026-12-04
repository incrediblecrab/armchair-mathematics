```python
from itertools import combinations, permutations, product
from functools import lru_cache
from pysat.solvers import Solver

def words(w=()):
    if len(w)==6:
        yield w
        return
    for x in range(max(w,default=-1)+2):
        if not len(w)%2 or w[-1]!=x:
            yield from words(w+(x,))

def canon(w):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in w)

S=tuple(words())
I={s:i for i,s in enumerate(S)}
P=tuple(permutations(range(3)))
@lru_cache(None)
def tf(m,p,rev=False):
    return sum(1<<I[canon(tuple(s[2*j+(k^rev)] for j in p for k in (0,1)))]
               for i,s in enumerate(S) if m>>i&1)

# Cross-check the 26 failures using just the six critical canonical masks
# and the unrestricted unions over their actual realizers and stabilizers.
critical=[tuple(int(s,16) for s in row.split()) for row in [
    "300180603000000 300180603000000",
    "1400a00300306d9eb 140001400a0030030ed9eb",
    "1c1c38e18501b007dbf3 3c3c38e18501b00fdbf3",
    "1dc03e01e87c05000000 3fc03e01e8fc05000000",
    "1c00700387e07000000 3c0070038fe07000000",
    "1c1df8efc0703f0703f3 7c3c3ff8ffc0f03f0f03f3"]]
bad=0
for i,(a,u) in enumerate(critical):
    for j,(b,v) in enumerate(critical[:i+1]):
        fail=[k for k,p in enumerate(P) if not a&tf(b,p,True)]
        if fail:
            print("Four-disjoint:",i,j,"lexicographic permutation indices",fail)
            assert all(not u&tf(v,P[k],True) for k in fail)
            bad+=len(fail)
assert bad==26

def relations(edges,ports,n):
    # All n actual vertices must obey the rule, the three new leaves need not.
    es=list(edges)+[(p,n+j) for j,p in enumerate(ports)]
    adj=[[] for _ in range(n+3)]
    for i,j in es:
        adj[i].append(j)
        adj[j].append(i)
    assert len(set(tuple(sorted(e)) for e in es))==len(es)
    assert all(len(adj[i])==3 for i in range(n))
    seq=tuple(y for j,p in enumerate(ports) for y in (p,n+j))
    X=lambda i,k:1+4*i+k
    four=[]
    for i in range(n+3):
        four.append([X(i,k) for k in range(4)])
        four.extend([-X(i,k),-X(i,t)] for k,t in combinations(range(4),2))
    for i,j in es:
        four.extend([-X(i,k),-X(j,k)] for k in range(4))
    for i in range(n):
        for ks in product(range(4),repeat=3):
            if len(set(ks))!=2:
                four.append([-X(j,k) for j,k in zip(adj[i],ks)])

    pair={e:j+1 for j,e in enumerate(combinations(range(n+3),2))}
    def E(i,j):return pair[tuple(sorted((i,j)))]
    inf=[[-E(i,j)] for i,j in es]
    for i,j,k in combinations(range(n+3),3):
        a,b,c=E(i,j),E(i,k),E(j,k)
        inf.extend([[-a,-b,c],[-a,b,-c],[a,-b,-c]])
    for i in range(n):
        xs=[E(a,b) for a,b in combinations(adj[i],2)]
        inf.append(xs)
        inf.extend([-a,-b] for a,b in combinations(xs,2))

    a=u=0
    with Solver(name="g3",bootstrap_with=four) as f,Solver(name="g3",bootstrap_with=inf) as g:
        for i,s in enumerate(S):
            if max(s)<4 and f.solve(assumptions=[X(j,k) for j,k in zip(seq,s)]):
                a|=1<<i
                model=set(f.get_model())
                col=[next(k for k in range(4) if X(v,k) in model) for v in range(n+3)]
                assert all(col[v]!=col[w] for v,w in es)
                assert all(len({col[w] for w in adj[v]})==2 for v in range(n))
            pins=[(1 if s[j]==s[k] else -1)*E(seq[j],seq[k]) for j,k in combinations(range(6),2)]
            if g.solve(assumptions=pins):
                u|=1<<i
    assert a&~u==0
    return a,u

# Rebuild the sole triangle relation pair outside the seed inventory, avoiding
# census IDs: take two disjoint triangles and this vertex-deleted cubic parent.
parent=[2096,2336,648,580,289,19,8328,1092,4114,8204,6272,1027,9472,4672]
z=10
orig=[x for x in range(14) if x!=z]
vmap={v:6+i for i,v in enumerate(orig)}
edges=[(vmap[x],vmap[y]) for x,y in combinations(orig,2) if parent[x]>>y&1]
cports=[i for i in orig if parent[z]>>i&1]
for shift in (0,3):
    edges+=list(combinations(range(shift,shift+3),2))
target=(int("1c1df8efc771fff703f3",16),int("7c3c3ff8ffc7f1ffff03f3",16))
found=False
for ext,prev,nxt in permutations(cports):
    seams=[(2,4),(5,vmap[prev]),(vmap[nxt],1)]
    ports=[0,3,vmap[ext]]
    a,u=relations(edges+seams,ports,19)
    for p in P:
        if (tf(a,p),tf(u,p))==target:
            print("Independently SAT-verified new order-19 pair.")
            print("Edges:",sorted(tuple(sorted(e)) for e in edges+seams))
            print("Ordered exposed ports:",[ports[i] for i in p])
            print("Exact four/unrestricted counts:",a.bit_count(),u.bit_count())
            print("Unrestricted-only states by number of boundary colours:",
                  {k:sum((target[1]^target[0])>>i&1 for i,s in enumerate(S) if max(s)+1==k)
                   for k in range(2,7)})
            found=True
            break
    if found:break
assert found
```
