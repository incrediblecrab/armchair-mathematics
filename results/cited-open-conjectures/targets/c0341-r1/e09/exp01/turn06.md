```python
from itertools import product
from functools import lru_cache
from collections import Counter
from random import Random
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

start=monotonic()
rng=Random(620913)
def ids(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def mask(it): return sum(1<<j for j in it)
def ed(u,v): return (u,v) if u<v else (v,u)
def X(i): return (9+i%9,i%9,18+i%9)
H=nx.Graph()
H.add_nodes_from(range(38))
for i in range(9):
    t,a,d=X(i); T,A,D=X(i+1); r=27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,T),(d,D)])
    H.add_edges_from((r,z) for z in (t,a,d,T,A,D))
edges=sorted(ed(u,v) for u,v in H.edges())
ix={e:i for i,e in enumerate(edges)}
def E(u,v): return ix[ed(u,v)]
U=(1<<108)-1
P=(1<<36)-1
internal=mask(j for j,(u,v) in enumerate(edges) if v<36)
assert internal.bit_count()==90
cy={3:[],5:[],7:[]}
def walk(v,u,seen,n,first,m):
    if n in cy and first<u and H.has_edge(u,v):
        cy[n].append(m|1<<E(u,v))
    if n<7:
        for w in H[u]:
            if w>v and not seen>>w&1:
                walk(v,w,seen|1<<w,n+1,w if n==1 else first,m|1<<E(u,w))
for v in H: walk(v,v,1<<v,1,-1,0)
assert [len(x) for x in cy.values()]==[72,252,2088]
group=[]
for a,d,sw in product(range(9),(-1,1),range(2)):
    def perm(v):
        if v>=36: return v^sw
        k,i=divmod(v,9)
        if sw and k in (1,2): k=3-k
        return 9*k+(a+d*i-(k==3 and d<0))%9
    group.append([E(perm(u),perm(v)) for u,v in edges])
def imgs(c):
    J=list(ids(c))
    return {mask(p[j] for j in J) for p in group}

# First search the necessary 36-vertex pole-deletion obstruction J.
# If a core J exists, solve the full problem with its edges planted.
# A failed extension rules out all supergraphs of J, not just J itself.
def formula(interior, fixed=0):
    s=Solver(name="cadical195")
    domain=internal if interior else U
    marks=list(ids(domain))
    s.append_formula([[-109-i,-109-j] for h,i in enumerate(marks) for j in marks[h+1:]])
    for j in marks: s.add_clause([-109-j,j+1])
    for n,C in cy.items():
        for c in C:
            if c&~domain: continue
            J=list(ids(c))
            s.add_clause([-j-1 for j in J]+([109+j for j in J] if n==7 else []))
    for j in ids(fixed): s.add_clause([j+1])
    return s

# On the core ONLY we may require minimality. Leaves are isolated K2
# components, and a degree-two vertex on a 4-cycle is impossible in a
# critical graph (its neighborhood is contained in that of its opposite).
# Use the full private-neighbor implication, not just these consequences.
def critical(s):
    nxt=216
    cache={}
    for z in range(36):
        for u,w in product([v for v in H[z] if v<36],repeat=2):
            if u==w: continue
            out=[-E(u,z)-1,-E(w,z)-1]
            for v in H[u]:
                if v>=36 or v in (w,z): continue
                a=E(u,v)+1
                if H.has_edge(w,v):
                    key=(a,-E(w,v)-1)
                    if key not in cache:
                        nxt+=1; cache[key]=nxt
                        for b in key: s.add_clause([-nxt,b])
                    a=cache[key]
                out.append(a)
            s.add_clause(out)
    return nxt

@lru_cache(maxsize=180000)
def induced(S):
    return mask(j for j,(u,v) in enumerate(edges) if S>>u&1 and S>>v&1)
def cliques(m,V,k=17,cap=96):
    adj=[V&~(1<<i) for i in range(38)]
    for j in ids(m):
        u,v=edges[j]; adj[u]&=~(1<<v); adj[v]&=~(1<<u)
    out=[]
    def visit(Q,h,S):
        if Q.bit_count()<h: return
        if h==1:
            for v in ids(Q):
                out.append(S|1<<v)
                if len(out)==cap: break
            return
        order=[]; bound=[]; r=Q; n=0
        while r:
            n+=1; T=r
            while T:
                b=T&-T; v=b.bit_length()-1
                r^=b; T=(T^b)&~adj[v]
                order.append(v); bound.append(n)
        for i in range(len(order)-1,-1,-1):
            if bound[i]<h: break
            v=order[i]; b=1<<v
            visit(Q&adj[v],h-1,S|b)
            if len(out)==cap: break
            Q^=b
    visit(V,k,0)
    return out

# Factor 17-set cuts across two arcs. A separator consists of X_0, X_4,
# and (in the extension solver) both poles. For fixed boundary vertices B,
# one integer threshold represents the largest possible interior selection
# on the left. Left witnesses force lower bounds, right witnesses upper
# bounds. Witnesses from different models thus combine automatically.
class Cuts:
    def __init__(self,s,nxt,full):
        self.s=s; self.top=nxt; self.var={}; self.seen=set()
        self.V=(1<<(38 if full else 36))-1
        self.sep=mask((*X(0),*X(4))) | ((3<<36) if full else 0)
        self.L=mask([z for i in (1,2,3) for z in X(i)]+list(range(27,31)))
        self.R=self.V&~(self.sep|self.L)
        assert not any((1<<u)&self.L and (1<<v)&self.R or
                       (1<<u)&self.R and (1<<v)&self.L for u,v in edges)
    def lit(self,B,h):
        key=(B,h)
        if key not in self.var:
            self.top+=1; self.var[key]=self.top
        return self.var[key]
    def add(self,S):
        B=S&self.sep
        for side in (0,1):
            I=S&(self.R if side else self.L)
            Z=induced(I|B)
            h=17-B.bit_count()-I.bit_count() if side else I.bit_count()
            v=self.lit(B,h)*(-1 if side else 1)
            key=(v,Z)
            if key not in self.seen:
                self.seen.add(key)
                self.s.add_clause([v]+[j+1 for j in ids(Z)])
    def direct(self,C):
        key=(0,C)
        if key not in self.seen:
            self.seen.add(key); self.s.add_clause([j+1 for j in ids(C)])

V38=(1<<38)-1
anchors=[int(x,16) for x in [
    "629fd5c39735c32e72cf63d2cad","1f8330bbe1fdc3e3727c3cfe9c9",
    "b43a9672ba32730b07b9f85d536","b90e497cba95c72b2bb7ecbd8d3",
    "6d277dd968f7c723a7d3acb953a"]]
def seed(C):
    for a in anchors:
        S=cliques(a,C.V,cap=192)
        for z in S: C.add(z)
        for c in sorted({induced(z) for z in S},key=int.bit_count)[:28]:
            for x in imgs(c): C.direct(x)
def progress(C,m):
    S=cliques(m,C.V)
    if not S: return False
    for z in S: C.add(z)
    cs=sorted({induced(z) for z in S},key=int.bit_count)
    for i,c in enumerate(cs[:16]):
        if i<2 and len(C.seen)<90000:
            for x in imgs(c): C.direct(x)
        else: C.direct(c)
    return True

s=formula(True)
C=Cuts(s,critical(s),False)
seed(C)
counts=Counter()
cache={}
logged=0
def extend(J,seconds):
    if J not in cache:
        h=formula(False,J); D=Cuts(h,216,True); seed(D)
        cache[J]=(h,D)
    h,D=cache[J]
    stop=min(start+273,monotonic()+seconds)
    while monotonic()<stop:
        h.conf_budget(18000)
        ok=h.solve_limited()
        if ok is None: continue
        if not ok:
            h.delete(); del cache[J]; return False
        M=set(h.get_model())
        m=mask(j for j in range(108) if j+1 in M)
        counts["extension models"]+=1
        if not progress(D,m):
            marks=[j for j in ids(m) if 109+j in M]
            j=marks[0] if marks else next(ids(m))
            F=nx.Graph(); F.add_nodes_from(H)
            F.add_edges_from(edges[k] for k in ids(m))
            a=max(map(len,nx.find_cliques(nx.complement(F))))
            u,v=edges[j]; G=F.copy(); G.remove_edge(u,v)
            G.add_edges_from([(u,38),(38,39),(39,v)])
            b=max(map(len,nx.find_cliques(nx.complement(G))))
            assert nx.check_planarity(G)[0] and b==a+1 and 120>7*b
            assert all(c&m!=c for c in cy[3]+cy[5])
            assert all(c&m!=c or c>>j&1 for c in cy[7])
            print("COUNTEREXAMPLE mask,edge,alphaF,alphaG",hex(m),edges[j],a,b,flush=True)
            return True
    return None

print("anchor alphas after deleting both poles:",
      [max(k for k in range(14,24) if cliques(a,P,k,1)) for a in anchors],flush=True)
# Keep unresolved cores separate: their blocking clauses in the outer
# solver are bookkeeping, not a proof of nonextendibility.
pending=[]
done=False
while monotonic()-start<270:
    s.conf_budget(20000)
    ok=s.solve_limited()
    if ok is None: continue
    if not ok:
        print("outer core search EXHAUSTED; unresolved cores",len(pending),flush=True)
        break
    M=set(s.get_model())
    m=mask(j for j in ids(internal) if j+1 in M)
    counts["core models"]+=1
    if progress(C,m): continue
    J=m
    order=list(ids(m)); rng.shuffle(order)
    for j in order:
        if not cliques(J^(1<<j),P,cap=1): J^=1<<j
    assert not cliques(J,P,cap=1)
    counts["cores"]+=1
    if logged<6:
        print("minimal pole-free obstruction",hex(J),"edges",J.bit_count(),
              "sevens",sum(c&J==c for c in cy[7]),"t",round(monotonic()-start,1),flush=True)
        logged+=1
    res=extend(J,2)
    if res is True:
        done=True; break
    if res is None: pending.append(J)
    else: counts["unextendible"]+=1
    for x in imgs(J): s.add_clause([-j-1 for j in ids(x)])
    if len(pending)>=10: break
while pending and not done and monotonic()-start<270:
    J=pending.pop(0)
    res=extend(J,6)
    if res is None: pending.append(J)
    elif res is False: counts["unextendible"]+=1
    else: done=True
print("counts",dict(counts),"unresolved planted cores",len(pending),
      "outer cuts",len(C.seen),"seconds",round(monotonic()-start,2),flush=True)
```
