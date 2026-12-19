```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter, deque
from threading import Timer
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

start = monotonic()
# Column i has A_i=i, T_i=9+i, D_i=18+i, R_i=27+i.
# R_i bisects A_i A_{i+1}; the poles are 36 and 37.
def X(i):
    i %= 9
    return (9+i, i, 18+i)

def pair(u,v):
    return tuple(sorted((u,v)))

H = nx.Graph()
H.add_nodes_from(range(38))
for i in range(9):
    t,a,d = X(i)
    tt,aa,dd = X(i+1)
    r = 27+i
    H.add_edges_from([(36,t),(37,d),(a,t),(a,d),(t,tt),(d,dd)])
    H.add_edges_from((r,v) for v in (t,a,d,tt,aa,dd))
edges = sorted(pair(u,v) for u,v in H.edges())
assert len(edges)==108 and nx.check_planarity(H)[0]
eid = {e:i+1 for i,e in enumerate(edges)}
def E(u,v):
    return eid[pair(u,v)]

reps = [(36,9),(0,9),(0,27),(9,10),(9,27)]
orb = Counter()
for u,v in edges:
    if max(u,v)>=36: c=0
    elif min(u,v)<9: c=2 if max(u,v)>=27 else 1
    else: c=4 if max(u,v)>=27 else 3
    orb[c]+=1
print("edge orbit sizes", [orb[i] for i in range(5)], flush=True)

s = Minisat22()
last=108
def new():
    global last
    last+=1
    return last
one=new()
s.add_clause([one])
def clause(xs):
    xs=set(xs)
    if one in xs or any(-x in xs for x in xs): return
    xs.discard(-one)
    s.add_clause(list(xs))
@lru_cache(None)
def and0(xs):
    if not xs: return one
    if len(xs)==1: return xs[0]
    z=new()
    for x in xs: s.add_clause([-z,x])
    s.add_clause([z]+[-x for x in xs])
    return z
def AND(xs):
    return and0(tuple(sorted(set(xs))))

q=[new() for _ in reps]
mark={E(*e):v for e,v in zip(reps,q)}
clause(q)
for x,y in combinations(q,2): clause([-x,-y])
for e,x in mark.items(): clause([-x,e])

cycles=Counter()
def dfs(root,path,es):
    u=path[-1]
    if len(path) in (3,5,7) and path[1]<u and H.has_edge(u,root):
        cycle=es+[E(u,root)]
        clause([-x for x in cycle]+([mark[x] for x in cycle if x in mark]
                                    if len(path)==7 else []))
        cycles[len(path)]+=1
    if len(path)<7:
        for v in H[u]:
            if v>root and v not in path:
                dfs(root,path+[v],es+[E(u,v)])
for v in H: dfs(v,[v],[])
print("all simple cycles by length", sorted(cycles.items()), flush=True)

# Minimize the edge set subject to retaining the marked edge and alpha<=16.
# Every remaining unmarked edge wz is then critical. If u and w share z,
# N(u) cannot be contained in N(w): in a 17-set after deleting wz one
# could replace z by u, obtaining a 17-set before the deletion.
for z in H:
    for u,w in product(H[z], repeat=2):
        if u==w: continue
        a,b=E(u,z),E(w,z)
        choices=[]
        for v in H[u]:
            if v in (z,w): continue
            terms=[E(u,v)]
            if H.has_edge(w,v): terms.append(-E(w,v))
            choices.append(AND(terms))
        clause([-a,-b]+choices+([mark[b]] if b in mark else []))

# Exact independence DP compiled into one-sided SAT implications.
# For an arc [i,j], boundary masks specify selected members of X_i,X_j.
# A table entry at h must be true if h interior vertices can be selected.
# Spoke/within-triple constraints are checked when the triple becomes interior.
bits=range(8)
wt=int.bit_count
@lru_cache(None)
def valid(i,m,p):
    t,a,d=X(i)
    L=[]
    if m&1 and m&2: L.append(-E(t,a))
    if m&2 and m&4: L.append(-E(a,d))
    if m&1 and p&1: L.append(-E(t,36))
    if m&4 and p&2: L.append(-E(d,37))
    return AND(L)

@lru_cache(None)
def leaf(i,a,b):
    u,v=X(i),X(i+1)
    L=[-E(u[k],v[k]) for k in (0,2) if a&b&(1<<k)]
    R=[-E(27+i,x[k]) for m,x in ((a,u),(b,v)) for k in range(3) if m&(1<<k)]
    return [AND(L), AND(L+R)]

@lru_cache(None)
def table(i,j,a,b,p):
    if j-i==1: return leaf(i,a,b)
    m=(i+j)//2
    inputs=[]
    guaranteed=0
    for c in bits:
        left=table(i,m,a,c,p)
        right=table(m,j,c,b,p)
        gate=valid(m,c,p)
        inputs.append((left,right,gate,wt(c)))
        if gate==one and one in left and one in right:
            guaranteed=max(guaranteed,wt(c)+max(h for h,x in enumerate(left) if x==one)
                           +max(h for h,x in enumerate(right) if x==one))
    n=4*(j-i)-3
    out=[one if h<=guaranteed else new() for h in range(n+1)]
    for h in range(guaranteed+2,n+1): clause([-out[h],out[h-1]])
    for L,R,g,k in inputs:
        for l,x in enumerate(L):
            if l+1<len(L) and x==L[l+1]: continue
            for r,y in enumerate(R):
                if r+1<len(R) and y==R[r+1]: continue
                if l+r+k>guaranteed: clause([-x,-y,-g,out[l+r+k]])
    return out

for p,a,b in product(range(4),bits,bits):
    L=table(0,4,a,b,p)
    R=table(4,9,b,a,p)
    need=17-wt(p)-wt(a)-wt(b)
    gates=[-valid(0,a,p),-valid(4,b,p)]
    for h,x in enumerate(L):
        j=max(0,need-h)
        if j<len(R): clause(gates+[-x,-R[j]])
print("compiled",last,"variables",s.nof_clauses(),"clauses;",
      round(monotonic()-start,2),"seconds",flush=True)

def odd_girth(G):
    ans=None
    for v in G:
        todo=deque([(v,0)]); dist={(v,0):0}
        while todo:
            u,p=todo.popleft()
            if (u,p)==(v,1):
                ans=dist[u,p] if ans is None else min(ans,dist[u,p])
                break
            for w in G[u]:
                key=w,1-p
                if key not in dist:
                    dist[key]=dist[u,p]+1; todo.append(key)
    return ans

for j,(e,sel) in enumerate(zip(reps,q)):
    seconds=min(48,(278-(monotonic()-start))/(5-j))
    if seconds<=0: break
    t=monotonic()
    timer=Timer(seconds,s.interrupt); timer.daemon=True; timer.start()
    try:
        ok=s.solve_limited(assumptions=[sel],expect_interrupt=True)
    finally:
        timer.cancel(); timer.join(); s.clear_interrupt()
    print("orbit",j,e,{None:"UNKNOWN",False:"UNSAT",True:"SAT"}[ok],
          round(monotonic()-t,2),"sec",flush=True)
    if ok:
        model=set(s.get_model())
        F=nx.Graph(); F.add_nodes_from(H)
        F.add_edges_from(edge for edge in edges if eid[edge] in model)
        G=F.copy(); G.remove_edge(*e); G.add_edges_from([(e[0],38),(38,39),(39,e[1])])
        def mis(Z): return max(nx.find_cliques(nx.complement(Z)),key=len)
        I,J=mis(F),mis(G)
        mask=sum(1<<i for i,edge in enumerate(edges) if eid[edge] in model)
        print("F mask, bit 0 = first lexicographic host edge:",hex(mask))
        print("F:",len(F),len(I),sorted(I),"G:",len(G),len(J),sorted(J),
              "odd girth",odd_girth(G),"planar",nx.check_planarity(G)[0],flush=True)
        assert len(J)==len(I)+1 and 3*len(G)>7*len(J) and odd_girth(G)>=9
        break
```
