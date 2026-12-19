```python
from collections import deque
from functools import cache
from itertools import combinations_with_replacement
from time import monotonic
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def v(r,i): return 9*r+i%9
X=nx.Graph()
for i in range(9):
    u,w,m=v(0,i),v(0,i+1),v(1,i)
    for pole,r in [(36,2),(37,3)]:
        p,q=v(r,i),v(r,i+1)
        for tri in [(u,m,p),(w,q,m),(pole,p,q),(m,q,p)]:
            nx.add_cycle(X,tri)
E=sorted(tuple(sorted(e)) for e in X.edges())
eid={e:j for j,e in enumerate(E)}
A=[sum(1<<j for j in X[i]) for i in range(38)]
ALL=(1<<38)-1
def bits(b):
    while b:
        x=b&-b
        yield x.bit_length()-1
        b-=x
C={l:[] for l in [3,5,7]}
def walk(path,used):
    u=path[-1]
    if len(path) in C and path[1]<u and A[u]>>path[0]&1:
        C[len(path)].append(tuple(eid[min(a,b),max(a,b)] for a,b
                            in zip(path,path[1:]+path[:1])))
    if len(path)<7:
        for w in bits(A[u]&~used&(-2<<path[0])):
            walk(path+[w],used|(1<<w))
for i in range(38): walk([i],1<<i)
assert [len(z) for z in C.values()]==[72,252,2088]

def mis_function(adj):
    @cache
    def f(m):
        if not m: return 0
        # Branch on a low-degree vertex: either take it or one of its neighbors.
        u=min(bits(m),key=lambda j:(adj[j]&m).bit_count())
        return 1+max(f(m&~(adj[j]|(1<<j))) for j in bits((adj[u]&m)|(1<<u)))
    return f
hostmis=mis_function(A)
assert hostmis(ALL)==13

def check(M,stretch):
    lens={j:1+2*sum(t in M for (i,h),t in stretch.items() if i==j)
          for j in range(len(E)) if j+1 in M}
    G=nx.Graph()
    G.add_nodes_from(range(38))
    adj=[0]*38
    for j,l in lens.items():
        u,w=E[j]
        adj[u]|=1<<w
        adj[w]|=1<<u
        z=len(G)
        nx.add_path(G,[u]+list(range(z,z+l-1))+[w])
    def og(G):
        best=float('inf')
        for root in G:
            q=deque([(root,0)])
            d={(root,0):0}
            while q:
                u,b=q.popleft()
                for w in G[u]:
                    key=w,1-b
                    if key not in d:
                        d[key]=1+d[u,b]
                        q.append(key)
            best=min(best,d.get((root,1),float('inf')))
        return best
    a=mis_function(adj)(ALL)
    R=sum(l//2 for l in lens.values())
    g=og(G)
    margin=3*len(G)-7*(a+R)
    assert nx.check_planarity(G)[0] and g>=9 and margin>0
    print("HIT: (u,v,length)",[(*E[j],l) for j,l in lens.items()],
          "alpha(H), R, n(G), odd girth, margin:",a,R,len(G),g,margin,flush=True)

def test(a,R,seconds):
    start=monotonic()
    pool=IDPool(start_from=109)
    s=Solver(name="cadical195")
    add=s.add_clause
    L={}
    stretch={}
    for j in range(108):
        for h in range(3):
            if h>=R:
                L[j,h]=j+1
                continue
            z,t=pool.id(),pool.id()
            L[j,h]=z
            stretch[j,h]=t
            for cl in [[-t,j+1],[-z,j+1],[-z,-t],[-(j+1),t,z]]: add(cl)
            if h: add([-t,stretch[j,h-1]])
    if stretch:
        s.append_formula(CardEnc.atmost(list(stretch.values()),bound=R,
                         vpool=pool,encoding=EncType.seqcounter).clauses)
    for l,cs in C.items():
        B=(7-l)//2
        for c in cs:
            if R<=B:
                add([-1-j for j in c])
            else:
                for inds in combinations_with_replacement(range(l),B):
                    add([-L[j,inds.count(i)] for i,j in enumerate(c)])

    gates={}
    def gate(es):
        if not es: return True
        if len(es)==1: return -(es[0]+1)
        if es not in gates:
            z=pool.id()
            gates[es]=z
            add([z]+[j+1 for j in es])
            for j in es: add([-z,-(j+1)])
        return gates[es]
    def clause(*lits):
        if not any(x is True for x in lits):
            add([x for x in lits if x is not False])
    def neg(x): return (not x) if isinstance(x,bool) else -x
    def ge(row,k):
        lo,hi,z=row
        if k<=lo: return True
        if k>hi: return False
        return z[k-lo-1]

    # Frontier threshold variables assert lower bounds on prefix MIS sizes.
    order=[v(r,i) for i in range(9) for r in (0,2,3,1)]+[36,37]
    old={0:(0,0,[])}
    U=F=0
    for u in order:
        U|=1<<u
        F0=F
        F=(F|A[u])&~U
        ms=[0]
        for j in bits(F): ms += [m|(1<<j) for m in ms]
        new={}
        for m in ms:
            left=old[m&F0]
            right=old[(m|(1<<u))&F0]
            es=tuple(eid[min(u,j),max(u,j)] for j in bits(A[u]&m))
            lo=max(left[0],right[0]+1 if not es else 0)
            hi=min(U.bit_count(),a-hostmis((ALL&~(U|F))|m))
            if hi<lo:
                print("UNSAT by host bound",a,R,flush=True)
                s.delete()
                return
            z=[pool.id() for k in range(lo+1,hi+1)]
            row=new[m]=(lo,hi,z)
            g=gate(es)
            for k in range(lo+1,hi+2):
                clause(neg(ge(left,k)),ge(row,k))
                clause(neg(g),neg(ge(right,k-1)),ge(row,k))
            for x,y in zip(z,z[1:]): add([-y,x])
            for j in bits(m):
                sup=new[m^(1<<j)]
                for k in range(max(sup[0]+1,lo),hi+1):
                    clause(neg(ge(row,k)),ge(sup,k))
        old=new
    print("a,R,vars,clauses,build_s",a,R,pool.top,s.nof_clauses(),
          round(monotonic()-start,2),flush=True)
    t=monotonic()
    res=None
    while res is None and monotonic()-t<seconds:
        s.conf_budget(1800)
        res=s.solve_limited()
    print("a,R,result,conflicts,solve_s",a,R,res,s.accum_stats()['conflicts'],
          round(monotonic()-t,2),flush=True)
    if res is True: check(set(s.get_model()),stretch)
    s.delete()

for a in (16,15,14,13):
    test(a,113-7*a,42)
```
