```python
import itertools as I, time, base64, zlib
from collections import Counter, defaultdict
from functools import lru_cache
import networkx as nx
from pysat.solvers import Glucose4
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

start = time.monotonic()
def parents():
    levels = {4:[nx.complete_graph(4)]}
    for n in (6,8,10,12):
        out, buckets = [], defaultdict(list)
        def add(h):
            key = tuple(sorted(tuple(sorted(ds.values())) for _,ds in nx.all_pairs_shortest_path_length(h)))
            if any(nx.is_isomorphic(h,g) for g in buckets[key]): return
            buckets[key].append(h)
            out.append(h)
        for g in levels[n-2]:
            for (a,b),(c,d) in I.combinations(g.edges(),2):
                h=g.copy()
                h.remove_edges_from([(a,b),(c,d)])
                h.add_edges_from([(a,n-2),(b,n-2),(c,n-1),(d,n-1),(n-2,n-1)])
                add(h)
        for g in levels.get(n-4,[]):
            a,b,c,d=range(n-4,n)
            for x,y in g.edges():
                h=g.copy()
                h.remove_edge(x,y)
                h.add_edges_from([(x,a),(y,b),(a,c),(a,d),(b,c),(b,d),(c,d)])
                add(h)
        for i in range(4,(n-2)//2+1,2):
            for g,h in I.product(levels[i],levels[n-2-i]):
                for (a,b),(c,d) in I.product(g.edges(),h.edges()):
                    u=nx.union(g,nx.relabel_nodes(h,{v:v+i for v in h}))
                    u.remove_edges_from([(a,b),(c+i,d+i)])
                    u.add_edges_from([(a,n-2),(b,n-2),(c+i,n-1),(d+i,n-1),(n-2,n-1)])
                    add(u)
        levels[n]=out
    assert [len(gs) for gs in levels.values()]==[1,2,5,19,85]
    return levels

def cnf(A,k):
    F=[]
    for v,row in enumerate(A):
        X=[1+k*v+a for a in range(k)]
        F.append(X)
        F.extend([-a,-b] for a,b in I.combinations(X,2))
        for w in row:
            if w>v: F.extend([-a,-(a+k*(w-v))] for a in X)
        if len(row)==1: continue
        assert len(row)==3
        u,w,z=[1+k*t for t in row]
        F.extend([-u-a,-w-a,-z-a] for a in range(k))
        F.extend([-u-a,-w-b,-z-c] for a,b,c in I.permutations(range(k),3))
    return F

def colors(s,A,k):
    M=s.get_model()
    c=[next(a for a in range(k) if M[k*v+a]>0) for v in range(len(A))]
    for v,row in enumerate(A):
        seen={c[w] for w in row}
        assert c[v] not in seen and (len(row)==1 or len(seen)==2)
    return c

@lru_cache(None)
def norm(t):
    d={a:i for i,a in enumerate(dict.fromkeys(t))}
    return tuple(d[a] for a in t)

U={k:sorted({norm(t) for t in I.product(range(k),repeat=6)
             if all(t[i]!=t[i+1] for i in (0,2,4))}) for k in (4,5)}
IX={k:{p:i for i,p in enumerate(U[k])} for k in U}
PS=list(I.permutations(range(3)))
pm={(k,p):[IX[k][tuple(a for j in p for a in state[2*j:2*j+2]) if False else
                    norm(tuple(a for j in p for a in state[2*j:2*j+2]))]
             for state in U[k]] for k in U for p in PS}

def signatures(g,t):
    n=len(g)
    A=[sorted(g[v]) for v in range(n)]+[[u] for u in t]
    for j,u in enumerate(t): A[u].append(n+j)
    B=[v for j in range(3) for v in (n+j,t[j])]
    masks={}
    for k in U:
        mask=0
        with Glucose4(bootstrap_with=cnf(A,k)) as s:
            for i,p in enumerate(U[k]):
                if s.solve(assumptions=[1+k*v+a for v,a in zip(B,p)]):
                    col=colors(s,A,k)
                    assert tuple(col[v] for v in B)==p
                    mask|=1<<i
        masks[k]=mask
    for p in PS:
        yield tuple(sum(1<<j for i,j in enumerate(pm[k,p]) if masks[k]>>i&1)
                    for k in (4,5)), tuple(t[j] for j in p)

reps={}
def register(g,t):
    for sig,ports in signatures(g,t):
        reps.setdefault(sig,(g,ports))

register(nx.empty_graph(1),(0,0,0))
for n,gs in parents().items():
    num=0
    for g in gs:
        G=nx.algorithms.isomorphism.GraphMatcher(g,g)
        aut=list(G.isomorphisms_iter())
        for v in sorted(g):
            if any(f[v]<v for f in aut): continue
            h=g.copy()
            h.remove_node(v)
            if not nx.is_connected(h): continue
            h=nx.convert_node_labels_to_integers(h,ordering='sorted')
            register(h,tuple(sorted(v for v in h if h.degree(v)==2)))
            num+=1
    print('parent order',n,'distinct connected vertex deletions',num,'cumulative ordered signature pairs',len(reps),flush=True)

# A replacement with fewer four-states and MORE five-states dominates for a
# counterexample search. Both relations must come from the same real fragment.
front=[]
for a,b in sorted((q for q in reps if q[1]),key=lambda q:(q[0].bit_count(),-q[1].bit_count(),q)):
    if not any((c&a)==c and (b&d)==b for c,d in front):
        front.append((a,b))
R=len(front)
ALL=(1<<R)-1
print('orbit universes', {k:len(u) for k,u in U.items()},'nonempty-five pairs',sum(bool(b) for a,b in reps),
      'undominated actual pairs',R,'elapsed',round(time.monotonic()-start,1),flush=True)
BAS={k:[sum(1<<r for r,q in enumerate(front) if q[k-4]>>j&1) for j in range(len(U[k]))] for k in U}
S={k:list(I.permutations(range(k),2)) for k in U}

@lru_cache(None)
def mat(k,e,a,b):
    # Cut state (right-port colour of previous tile, left-port colour of next).
    allowed=[c for c in range(k) if c!=e and (c!=a if a==b else c in (a,b))]
    rows=[]
    for x,y in S[k]:
        row=[]
        for z,w in S[k]:
            mask=0
            for c in allowed:
                mask|=BAS[k][IX[k][norm((x,y,w,z,e,c))]]
            row.append(mask)
        rows.append(row)
    return rows

ORD=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
PAT=sorted((p for p in I.product(range(4),repeat=5) if all(p[i]!=p[i-1] for i in range(5))
            and norm(p)==p),key=lambda p:(-len(set(p)),p))
assert len(ORD)==12 and len(PAT)==10
def canon_cycle(o):
    return min(q[i:]+q[:i] for q in (o,o[::-1]) for i in range(5))
def orbit(o):
    return {canon_cycle(tuple((j+s*v)%5 for v in o)) for j in range(5) for s in (-1,1)}
classes=[(o,len(orbit(o))) for o in ORD if o==min(orbit(o))]
assert sum(m for _,m in classes)==12
print('cyclic port order classes under relabelling/reflection of the gadget ring',classes,flush=True)

def mats(k,o,p):
    loc=[None]*5
    for i,j in enumerate(o):
        loc[j]=mat(k,p[i],min(p[i-1],p[(i+1)%5]),max(p[i-1],p[(i+1)%5]))
    return loc

def exact_hit(o,sel):
    A=[]; ports=[]
    for r in sel:
        g,t=reps[front[r]]
        off=len(A)
        A.extend([sorted(off+w for w in g[v]) for v in range(len(g))])
        ports.append(tuple(off+u for u in t))
    n=len(A)
    A.extend([[] for _ in range(5)])
    def join(u,v):
        A[u].append(v); A[v].append(u)
    for i,j in enumerate(o):
        join(ports[i][1],ports[(i+1)%5][0])
        join(n+i,n+(i+1)%5)
        join(n+i,ports[j][2])
    A=[sorted(row) for row in A]
    assert all(len(set(row))==len(row)==3 and i not in row for i,row in enumerate(A))
    with Glucose4(bootstrap_with=cnf(A,5)) as s:
        assert s.solve(assumptions=[1+5*(n+i)+i for i in range(5)])
        w=colors(s,A,5)
    F=cnf(A,4)
    with Glucose4(bootstrap_with=F,with_proof=True) as s:
        assert not s.solve()
        proof=s.get_proof()
    print('HIT sorted adjacency',A,'direct five witness',w,'four clauses',len(F),'DRAT lines',len(proof),flush=True)
    print('DRAT zlib/base64',base64.b64encode(zlib.compress(('\n'.join(proof)+'\n').encode())).decode(),flush=True)
    raise SystemExit

def design(o):
    pool=IDPool()
    F=[]
    def one(name,n):
        vs=[pool.id((name,i)) for i in range(n)]
        F.extend(CardEnc.equals(vs,bound=1,vpool=pool,encoding=EncType.seqcounter).clauses)
        return vs
    X=[one(('tile',j),R) for j in range(5)]
    T=[one(('rainbow cut',j),20) for j in range(5)]
    @lru_cache(None)
    def support(j,M):
        assert M not in (0,ALL)
        z=pool.id(('support',j,M))
        # Encode z using the smaller side of the partition (exactly one tile).
        if M.bit_count()>R//2: M,z=ALL^M,-z
        lits=[X[j][i] for i in range(R) if M>>i&1]
        F.extend([[-v,z] for v in lits]); F.append([-z]+lits)
        return pool.id(('support',j, (ALL^M if z<0 else M)))
    for j,matr in enumerate(mats(5,o,tuple(range(5)))):
        for u,row in enumerate(matr):
            for v,M in enumerate(row):
                if M==ALL: continue
                cl=[-T[j][u],-T[(j+1)%5][v]]
                if M: cl.append(support(j,M))
                F.append(cl)
    # A nonclosing four-pattern has an exact certificate: propagate reachable
    # cut states from each starting state and forbid return to that same state.
    for pi,p in enumerate(PAT):
        H=mats(4,o,p)
        for st in range(12):
            prev=None
            for j in range(5):
                nxt=[pool.id(('reach',pi,st,j,v)) for v in range(12)] if j!=4 else None
                for u in ([st] if j==0 else range(12)):
                    for v in ([st] if j==4 else range(12)):
                        M=H[j][u][v]
                        if not M: continue
                        clause=[]
                        if prev is not None: clause.append(-prev[u])
                        if M!=ALL: clause.append(-support(j,M))
                        if nxt is not None: clause.append(nxt[v])
                        F.append(clause)
                prev=nxt
    with Glucose4(bootstrap_with=F) as s:
        s.conf_budget(30000)
        ans=s.solve_limited()
        print('outer order',o,'design variables/clauses',pool.top,len(F),
              'counterexample design SAT?',ans,'conflicts',s.accum_stats()['conflicts'],
              'elapsed',round(time.monotonic()-start,1),flush=True)
        if ans:
            positive=set(v for v in s.get_model() if v>0)
            sel=[next(i for i,v in enumerate(row) if v in positive) for row in X]
            exact_hit(o,sel)
        return ans

results=[design(o) for o,_ in classes]
print('all 12 port orders covered',all(ans is False for ans in results),'class results',results,flush=True)
```
