```python
from itertools import product, permutations, combinations
from functools import lru_cache, reduce
from collections import Counter
import operator, time
import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
def edge(a,b):
    return (a,b) if a < b else (b,a)
def boundary(f):
    return [edge(x,y) for x,y in zip(f,f[1:]+f[:1])]
rim = boundary(list(range(5)))
inner = [(0,10),(3,10),(4,5),(5,6),(5,9),(6,7),(6,10),(7,8),(8,9),(9,10)]
A = nx.Graph(rim+inner)
E = rim+inner
H = set()
def walk(p):
    if len(p)==5:
        if A.has_edge(p[-1],p[0]):
            H.add(sum(1<<E.index(e) for e in boundary(p)))
        return
    for v in A[p[-1]]:
        if v>p[0] and v not in p:
            walk(p+[v])
for v in A:
    walk([v])
assert len(H)==8

col = [sum(1<<i for i in s) for s in combinations(range(5),2)]
per = [[col.index(sum(1<<p[i] for i in range(5) if a>>i&1)) for a in col]
       for p in permutations(range(5))]
oid, reps = {}, []
for t in product(range(10),repeat=3):
    if t not in oid:
        j=len(reps)
        reps.append(t)
        for p in per:
            oid[tuple(p[a] for a in t)]=j
D = [sum(1<<j for j,b in enumerate(col) if not a&b) for a in col]
T = [1023^(1<<i) for i in range(10)]
@lru_cache(None)
def ext(s):
    adj=[[] for _ in range(11)]
    for j,(u,v) in enumerate(inner):
        L=T if s>>j&1 else D
        adj[u].append((v,L))
        adj[v].append((u,L))
    def solve(dom,todo):
        if not todo:
            return True
        u=min(todo,key=lambda x:dom[x].bit_count())
        rest=todo-{u}
        o=dom[u]
        while o:
            b=o&-o
            o^=b
            q=dom.copy()
            for v,L in adj[u]:
                if v in rest:
                    q[v]&=L[b.bit_length()-1]
                    if not q[v]:
                        break
            else:
                if solve(q,rest):
                    return True
        return False
    ans=0
    for j,t in enumerate(reps):
        d=[1023]*11
        for u,a in zip((0,3,4),t):
            for v,L in adj[u]:
                d[v]&=L[a]
        if solve(d,set(range(5,11))):
            ans|=1<<j
    return ans
def minimal(vals):
    out=[]
    for a in sorted(set(vals),key=lambda x:(x.bit_count(),x)):
        if not any(a&b==b for b in out):
            out.append(a)
    return out
local=[[]]
for r in range(1,32):
    unmet=[c>>5 for c in H if not c&r]
    local.append(minimal(ext(s) for s in minimal(s for s in range(1024)
                                                 if all(s&c for c in unmet))))
print("exact minimal interior triple-orbit masks, indexed by rim mask:",local,flush=True)

wid,words={},[]
for t in product(range(10),repeat=5):
    if t[0]!=0 or t in wid or any(t[i]==t[(i+1)%5] for i in range(5)):
        continue
    j=len(words)
    words.append(t)
    for p in per:
        if p[0]==0:
            wid[tuple(p[a] for a in t)]=j
assert len(words)==512
bad=[sum(1<<i for i in range(5) if col[t[i]]&col[t[(i+1)%5]]) for t in words]
P=[[(a+d*i)%5 for i in range(5)] for a,d in product(range(5),(1,-1))]
typ,elig={},{}
for r in range(1,32):
    elig[r]=sum(1<<i for i,b in enumerate(bad) if not b&~r)
    vals=[]
    for p in P:
        rp=sum(((r>>rim.index(e))&1)<<i for i,e in enumerate(boundary(p)))
        ids=[oid[t[p[0]],t[p[3]],t[p[4]]] for t in words]
        for h in local[rp]:
            vals.append(elig[r]&sum(1<<i for i,j in enumerate(ids) if h>>j&1))
    typ[r]=minimal(vals)
print("numbers of irredundant dihedral disk types:",[len(typ[r]) for r in range(1,32)],flush=True)

G=nx.dodecahedral_graph()
faces=[(0,1,2,3,19),(0,1,8,9,10),(0,10,11,18,19)]
B=sorted(set(e for f in faces for e in boundary(f)))
rows=[[B.index(e) for e in boundary(f)] for f in faces]
actions=[[B.index(edge(p[u],p[v])) for u,v in B]
         for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter() if p[0]==0]
def images(m):
    return {sum(1<<a[i] for i in range(12) if m>>i&1) for a in actions}
def x(v,a):
    return 1+10*v+a
def flag(j,i):
    return 213+512*j+i
S=Solver(name="g4")
cl=S.add_clause
for v in G:
    cl([x(v,a) for a in range(10)])
    for a,b in combinations(range(10),2):
        cl([-x(v,a),-x(v,b)])
cl([x(0,0)])
for u,v in G.edges:
    e=edge(u,v)
    for a,b in product(range(10),repeat=2):
        if col[a]&col[b]:
            cl([-x(u,a),-x(v,b)]+([201+B.index(e)] if a!=b and e in B else []))
for j,f in enumerate(faces):
    for t,i in wid.items():
        cl([-x(v,a) for v,a in zip(f[1:],t[1:])]+[flag(j,i)])
@lru_cache(None)
def forbid(j,r,mask):
    h=elig[r]&~mask
    q=[]
    while h:
        b=h&-h
        h^=b
        q.append(-flag(j,b.bit_length()-1))
    return q
counts=Counter()
def oracle(ms):
    ass=base.copy()
    for j,(r,mask) in enumerate(zip(rs,ms)):
        ass+=forbid(j,r,mask)
    counts["sat_calls"]+=1
    if not S.solve(assumptions=ass):
        return None
    pos=set(S.get_model())
    z=[next(i for i in range(10) if x(v,i) in pos) for v in range(20)]
    for u,v in G.edges:
        e=edge(u,v)
        assert z[u]!=z[v] and (not col[z[u]]&col[z[v]] or e in B and m>>B.index(e)&1)
    ids=[wid[tuple(z[v] for v in f)] for f in faces]
    assert all(mask>>w&1 for mask,w in zip(ms,ids))
    return ids

done=set()
fails=[]
for m in range(4096):
    if m in done:
        continue
    orbit=images(m)
    done.update(orbit)
    rs=[sum(((m>>b)&1)<<i for i,b in enumerate(row)) for row in rows]
    if not all(rs):
        continue
    if time.monotonic()-start>260:
        print("stopping before representative",m,flush=True)
        break
    base=[-201-i for i in range(12) if not m>>i&1]
    types=[typ[r] for r in rs]
    common=[reduce(operator.and_,ts) for ts in types]
    counts["tested_rims"]+=len(orbit)
    if all(common) and oracle(common) is not None:
        counts["uniform_rims"]+=len(orbit)
        continue
    n0,n1,n2=map(len,types)
    pending=[[(1<<n2)-1 for j in range(n1)] for i in range(n0)]
    failed=0
    for i in range(n0):
        for j in range(n1):
            while pending[i][j]:
                k=(pending[i][j]&-pending[i][j]).bit_length()-1
                ids=oracle([ts[h] for ts,h in zip(types,(i,j,k))])
                if ids is None:
                    if not failed and len(fails)<16:
                        fails.append((m,tuple(rs),(i,j,k)))
                    failed+=1
                    pending[i][j]^=1<<k
                    continue
                groups=[[a for a,mask in enumerate(ts) if mask>>w&1]
                        for ts,w in zip(types,ids)]
                g2=sum(1<<h for h in groups[2])
                for a,b in product(*groups[:2]):
                    pending[a][b]&=~g2
    counts["refined_rims"]+=len(orbit)
    counts["refined_type_triples"]+=n0*n1*n2
    counts["failed_type_triples"]+=failed
    if failed:
        counts["rims_with_failure"]+=len(orbit)
print("outside edges kept direct; counts:",dict(counts))
print("first failed representatives and type indices:",fails)
print("seconds:",round(time.monotonic()-start,1))
S.delete()
```
