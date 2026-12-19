```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Complementary anchor pairs whose two induced blocks each have size 12.
# The vertex p outside the blocks must be blue to a mark on EACH side.
# Criticality has a strong consequence: every blue cross edge must have
# both endpoints red to p. A private K5 necessarily uses p and two
# vertices of each triangle-free red block.
start = monotonic()
V = tuple(range(12))
ALL = 4095
E = list(combinations(V,2))
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u
def vs(t): return sum(1<<i for i in t)

sub=[1]*4096
for m in range(1,4096):
    b=m&-m
    sub[m]=sub[m^b] | (sub[m^b]<<b)
ok=[]
for n in V:
    M=(1<<n)-1
    row=[(1<<(M+1))-1]
    for j in range(n):
        good=sum(1<<r for r in range(M+1) if not ((M^r)&((M^r)-1)&(1<<j)))
        row += [x&good for x in row]
    ok.append(row)
cat=[]
def grow(n,ind,right,four,g):
    if n==12:
        cat.append(g)
        return
    M=(1<<n)-1
    opts=ind & ok[n][four]
    while opts:
        q=opts&-opts
        opts^=q
        r=q.bit_length()-1
        b=M^r
        h=right&b
        grow(n+1,ind|((ind&sub[b])<<(1<<n)),right|b,
             four|(b&((1<<max(0,h.bit_length()-1))-1)),
             g|(r<<(n*(n-1)//2)))
grow(0,1,0,0,0)
assert len(cat)==301

def col(a,b): return b*(b-1)//2+a
def graph(g):
    G=nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from((a,b) for a,b in E if g>>col(a,b)&1)
    return G
def remap(o):
    lo=[vs(o[i] for i in bits(m)) for m in range(64)]
    hi=[vs(o[i+6] for i in bits(m)) for m in range(64)]
    return [lo[m&63]|hi[m>>6] for m in range(4096)]

types=[]
owners=[]
for g in sorted(cat):
    G=graph(g)
    for k,H in enumerate(types):
        iso=nx.isomorphism.GraphMatcher(G,H)
        if iso.is_isomorphic():
            owners.append((k,g,tuple(iso.mapping[v] for v in V)))
            break
    else:
        owners.append((len(types),g,V))
        types.append(G)
assert len(types)==5

# For every order and every possible insertion of p, compute the masks
# of its blue contacts that do NOT complete any of the five AP edges.
path=((0,5),(1,5),(1,4),(2,4),(2,3))
patterns=[]
for Q in combinations(V,5):
    for h in range(6):
        seq=Q[:h]+(-1,)+Q[h:]
        need=touch=0
        for a,b in path:
            u,v=seq[a],seq[b]
            if u<0 or v<0:
                touch|=1<<max(u,v)
            else:
                need|=1<<col(u,v)
        patterns.append((need,touch, Q[h-1]+1 if h else 0,Q[h] if h<5 else 12))
superbit={t:sum(1<<m for m in range(4096) if (m&t)==t) for _,t,_,_ in set(patterns[:0])}
for t in {t for _,t,_,_ in patterns}:
    superbit[t]=sum(1<<m for m in range(4096) if (m&t)==t)
orbit=[]
for G in types:
    maps=[remap(tuple(d[i] for i in V)) for d in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    orbit.append(list(map(min,zip(*maps))))
    del maps
valid=[set() for _ in types]
for k,g,o in owners:
    bad=[0]*13
    for need,t,lo,hi in patterns:
        if not (need&g):
            val=superbit[t]
            for j in range(lo,hi+1): bad[j]|=val
    intersection=bad[0]
    for v in bad[1:]: intersection &= v
    perm=remap(o)
    for m in bits(((1<<4096)-1)^intersection):
        valid[k].add(orbit[k][perm[m]])
allowed=[tuple(c in valid[k] for c in orb) for k,orb in enumerate(orbit)]

class Side:
    def __init__(self,k,X):
        G=types[k]
        self.k,self.X,self.Z=k,X,ALL^X
        self.e=66-G.number_of_edges()
        self.cost=X.bit_count()
        self.edges=[(a,b) for a,b in G.edges if not X&(1<<a|1<<b)]
        z=tuple(bits(self.Z))
        self.tau=len(z)-max(len(c) for c in nx.find_cliques(nx.complement(G.subgraph(z))))
        self.base=[11-G.degree(v)+((X>>v)&1) for v in V]
        self.roots=[]
        for a,b in G.edges:
            if not X&(1<<a|1<<b): continue
            if min(self.base[a],self.base[b])<6: continue
            # Replacing a mark by a vertex red to the other mark must
            # not lower the minimum red K4's degree sum.
            demands=[6]*12
            for v in G[b]:
                if v!=a: demands[v]=max(demands[v],self.base[a])
            for v in G[a]:
                if v!=b: demands[v]=max(demands[v],self.base[b])
            if any(demands[v]>self.base[v] for v in bits(X)): continue
            self.roots.append((a,b,self.base[a]+self.base[b],demands))
        self.forbid=[]
        for m in range(1,4096):
            if m&X or allowed[k][m]: continue
            if all(allowed[k][m^(1<<v)] for v in bits(m)):
                self.forbid.append(tuple(bits(m)))
        self.code=(k,X)
    @lru_cache(None)
    def lb(self,t):
        # A disjoint matching of red edges charges independent lower
        # bounds of t cross edges each, plus any unmet vertex minima.
        d=[max(0,6-z) for z in self.base]
        adj=[0]*12
        for a,b in self.edges:
            adj[a]|=1<<b
            adj[b]|=1<<a
        @lru_cache(None)
        def f(m):
            if not m: return 0
            b=m&-m; i=b.bit_length()-1
            rest=m^b
            return max([f(rest)] + [f(rest^(1<<j))+max(0,t-d[i]-d[j]) for j in bits(adj[i]&rest)])
        return sum(d)+f(self.Z)

sides=[]
for k,G in enumerate(types):
    keep=[]
    for X in sorted(valid[k]):
        if not X or any(12-G.degree(v)<6 or all(X&(1<<u) for u in G[v]) for v in bits(X)):
            continue
        A=Side(k,X)
        if A.roots: keep.append(A)
    sides.extend(keep)
    print("type",k,"blue edges",66-G.number_of_edges(),"orderable contact orbits",len(valid[k]),
          "rootable critical candidates",len(keep),flush=True)

st=Counter()
queue=[]
for ia,A in enumerate(sides):
    for B in sides[ia:]:
        st['shape pairs']+=1
        h=90-A.e-B.e-A.cost-B.cost
        if A.cost+B.cost<6 or h<0: continue
        st['degree(p) and budget']+=1
        if max(A.lb(B.tau),B.lb(A.tau))>h: continue
        st['matching cover lower bound']+=1
        if not any(a[2]+b[2] in (27,28) for a in A.roots for b in B.roots): continue
        queue.append((A,B,h))
print("rooted disjoint-T pair filters",dict(st),"to solve",len(queue),
      "cut budgets",dict(Counter(h for _,_,h in queue)),"seconds",round(monotonic()-start,1),flush=True)

def formula(A,B,h):
    I,J=tuple(bits(A.Z)),tuple(bits(B.Z))
    idc={(a,b):t+1 for t,(a,b) in enumerate((a,b) for a in I for b in J)}
    n=len(idc); cs=[]
    def card(l,b,kind,cond=None):
        nonlocal n
        if (kind=='ge' and b<=0) or (kind=='le' and b>=len(l)): return
        prefix=[] if cond is None else [-cond]
        if (kind!='le' and b>len(l)) or (kind!='ge' and b<0):
            cs.append(prefix); return
        if b==0:
            cs.extend(prefix+[-v] for v in l)
        elif b==len(l):
            cs.extend(prefix+[v] for v in l)
        else:
            c={'le':CardEnc.atmost,'ge':CardEnc.atleast,'eq':CardEnc.equals}[kind](
                lits=l,bound=b,top_id=n,encoding=EncType.seqcounter)
            n=max(c.nv,n); cs.extend(prefix+v for v in c.clauses)
    card(list(idc.values()),h,'eq')
    # A red K5 iff p plus a red edge from each side has its four
    # crossing edges red. All crossing edges involving X are red.
    rects=[]
    witnesses=[[] for _ in range(len(idc)+1)]
    for a,c in A.edges:
        for b,d in B.edges:
            q=[idc[a,b],idc[a,d],idc[c,b],idc[c,d]]
            rects.append(q); cs.append(q)
            for x in q:
                n+=1
                witnesses[x].append(n)
                cs.extend([[-n,-y] for y in q if y!=x])
    for x in idc.values():
        cs.append([-x]+witnesses[x])
    cellsA={a:[idc[a,b] for b in J] for a in I}
    cellsB={b:[idc[a,b] for a in I] for b in J}
    for a in I:
        for q in B.forbid: cs.append([-idc[a,b] for b in q])
    for b in J:
        for q in A.forbid: cs.append([-idc[a,b] for a in q])
    groups=[]
    for S,cells in ((A,cellsA),(B,cellsB)):
        role=[]
        for a,b,s,dem in S.roots:
            n+=1; sel=n
            role.append((sel,s))
            for u in (a,b):
                cs.extend([[-sel,-v] for v in cells.get(u,[])])
            for v,L in cells.items():
                if dem[v]>6: card(L,dem[v]-S.base[v],'ge',sel)
        cs.append([v for v,_ in role])
        for v,L in cells.items(): card(L,6-S.base[v],'ge')
        groups.append(role)
    for i,di in groups[0]:
        for j,dj in groups[1]:
            if di+dj not in (27,28): cs.append([-i,-j])
    return cs,idc

counts=Counter()
sample={}
surv=[]
for i,(A,B,h) in enumerate(queue):
    if monotonic()-start>280: break
    cs,ids=formula(A,B,h)
    with Solver(name='g4',bootstrap_with=cs) as sol:
        sol.conf_budget(1800)
        ans=sol.solve_limited()
        if ans:
            model=set(sol.get_model())
            cross=tuple((a,b) for (a,b),v in ids.items() if v in model)
            assert len(cross)==h
            surv.append((A.code,B.code,cross))
    counts[str(ans)]+=1
    sample.setdefault(str(ans),(A.code,B.code,h))
print("rectangle-critical SAT with compatible marks and individual order projections:",
      dict(counts),"not run",len(queue)-sum(counts.values()),"sample shapes",sample)
print("first surviving partial graphs (type,X on each side, cross blue pairs):",surv[:3])
print("representatives as red lex masks:",[hex(sum((1<<i) for i,(a,b) in enumerate(E) if G.has_edge(a,b))) for G in types],
      "seconds",round(monotonic()-start,1))
```
