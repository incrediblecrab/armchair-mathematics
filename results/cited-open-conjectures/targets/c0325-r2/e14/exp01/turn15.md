```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool

# b=10. A seven-blue pencil was excluded by turn 13. Turn 11 leaves
# either six reds with h or six reds with a blue. In the latter case
# the heights of A,B,h in turn 14 must be distinct: neither A nor B can
# share h's horizontal line (rainbow triple); if A and B share a row,
# z is its only blue and every finite blue is on h's row, a blue pencil.
# Here put six reds and h at infinity. Enumerate blue sweep skeletons.
def bits(t):
    while t:
        a=t&-t
        yield a.bit_length()-1
        t-=a

def skeletons(n,k,W):
    m=n-k; goal=tuple(reversed(range(m))); slack=W-(k-1)-k*m
    @lru_cache(None)
    def moves(p):
        z=[]
        for c in range(1,1<<(m-1)):
            if any(c>>i&1 and p[i]>p[i+1] for i in range(m-1)): continue
            q=list(p); G=[]; i=0
            while i<m:
                j=i
                while j+1<m and c>>j&1: j+=1
                if j>i:
                    G.append(sum(1<<u for u in p[i:j+1]))
                    q[i:j+1]=p[i:j+1][::-1]
                i=j+1
            g=tuple(sorted(G)); mx=max(t.bit_count() for t in g)
            if mx<k: z.append((tuple(q),g,1,0))
            if len(g)==1 and mx<=k and mx-1<=slack: z.append((tuple(q),g,0,mx-1))
        return z
    @lru_cache(None)
    def ok(p,d,s):
        return p==goal or any(u<=d and v<=s and ok(q,d-u,s-v) for q,g,u,v in moves(p))
    raw=set()
    def visit(p,d,s,G,T):
        if p==goal:
            raw.add(tuple(sorted(T+(((1<<k)-1)<<m,)+tuple(
                t|(1<<(m+i)) for i,g in enumerate(sorted(G)) for t in g))))
            return
        for q,g,u,v in moves(p):
            if (not G and not u) or u>d or v>s or not ok(q,d-u,s-v): continue
            visit(q,d-u,s-v,G+((g,) if u else ()),T+(g if not u and v>=2 else ()))
    assert slack<m-1
    visit(tuple(range(m)),k,slack,(),())
    buckets=defaultdict(list)
    for T in sorted(raw):
        g=nx.Graph()
        for i in range(n): g.add_node(i,kind=0)
        for j,t in enumerate(T,n):
            g.add_node(j,kind=t.bit_count()); g.add_edges_from((i,j) for i in bits(t))
        sig=tuple(sorted(tuple(sorted(t.bit_count() for t in T if t>>i&1)) for i in range(n)))
        if not any(nx.is_isomorphic(g,h,node_match=lambda a,b:a["kind"]==b["kind"]) for h in buckets[sig]):
            buckets[sig].append(g)
            yield T

def flats(n,V):
    return V+tuple(t for i,j in combinations(range(n),2) for t in [(1<<i)|(1<<j)]
                   if all(t&f!=t for f in V))

def problem(V,n=10):
    P=list(combinations(range(n),2)); F=flats(n,V)
    L={p:j for j,f in enumerate(F) for p in combinations(bits(f),2)}
    pool=IDPool(); c=[]
    def amo(v): c.extend([[-a,-b] for a,b in combinations(v,2)])
    def one(v): c.append(v); amo(v)
    # A and B are finite reds. Each has 6 distinct red-direction rays
    # already containing one blue. At most four more blues can lie on
    # exceptional secants through that center. Exceptional secants use
    # disjoint blue labels globally, because every blue is unsafe.
    # Enumerate feasible exceptional patterns per center (one or two
    # blue flats); Ungar requires at least three exceptional directions.
    patterns=[(i,) for i,f in enumerate(F) if f.bit_count()<=n-6]
    patterns += [(i,j) for i,j in combinations(range(len(F)),2)
                 if not F[i]&F[j] and (F[i]|F[j]).bit_count()<=n-6]
    # Break exchange of A,B by giving A two exceptional secants.
    pat=[[(g,pool.id()) for g in patterns if a or len(g)==2] for a in range(2)]
    def linear_amo(v):
        last=None
        for x in v:
            u=pool.id()
            c.append([-x,u])
            if last:
                c.extend(([-last,u],[-last,-x]))
            last=u
    for row in pat:
        lits=[x for g,x in row]; c.append(lits); linear_amo(lits)
    ex=[[pool.id() for _ in F] for a in range(2)]
    for a,row in enumerate(pat):
        for i,v in enumerate(ex[a]):
            occ=[x for g,x in row if i in g]
            c.append([-v]+occ); c.extend([[-x,v] for x in occ])
    X=[[pool.id() for t in range(14)] for f in F]
    for i,x in enumerate(X):
        one(x)
        for z in x[1::2]: c.append([-z,ex[0][i],ex[1][i]])
        for z in x[::2]:
            c.extend(([-z,-ex[0][i]],[-z,-ex[1][i]]))
    for j in range(n):
        inc=[i for i,f in enumerate(F) if f>>j&1]
        amo([ex[a][i] for a in range(2) for i in inc])
        for t in range(0,14,2): amo([X[i][t] for i in inc])
    o={p:[pool.id() for d in range(14)] for p in P}
    for p,row in o.items():
        for d,u in enumerate(row):
            v=row[d+1] if d<13 else -row[0]
            x=X[L[p]][d]
            c.extend(([-x,u,v],[-x,-u,-v],[x,-u,v],[x,u,-v]))
    for i,j,k in combinations(range(n),3):
        for a,b,d in zip(o[i,j],o[j,k],o[i,k]): c.extend(([-a,-b,d],[a,b,-d]))
    j=V.index(max(V,key=int.bit_count))
    c.extend(([X[j][0],X[j][1]],[o[0,1][0]]))
    return c,F,X,pat

start=monotonic()
for k in (6,5,4):
    V0=list(skeletons(10,k,30))
    hist=Counter(); alive=[]
    for i,V in enumerate(V0):
        W=sum(t.bit_count()-1 for t in flats(10,V))
        if W not in (27,29,30): continue
        c,F,X,pat=problem(V)
        with Solver(name='cadical195',bootstrap_with=c) as solver:
            solver.conf_budget(18000)
            res=solver.solve_limited()
            hist[W,str(res)]+=1
            if res is not False:
                alive.append((i,V,res))
                if res and hist[W,'True']==1:
                    model=set(solver.get_model())
                    print("sample projected skeleton",W,V,
                          "exceptional secants",[[F[j] for g,x in row if x in model for j in g] for row in pat],
                          "regular classes",[[f for f,x in zip(F,X) if x[t] in model] for t in range(0,14,2)],flush=True)
    print("b=10 six reds+h at infinity, blue max",k,"sweep isotypes",len(V0),"tests",dict(hist),
          "not excluded",alive,"elapsed",round(monotonic()-start,1),flush=True)
```
