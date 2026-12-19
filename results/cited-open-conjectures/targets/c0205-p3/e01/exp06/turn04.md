```python
from collections import Counter
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Same parallel modules, now k=3, r=6. With q back arcs B->A the A
# layer has 3r-3-q arcs, so h >= r+3+q = 9+q. The forest has h<=11.
start = monotonic()
deadline = start + 265
r, n = 6, 12
A, B = range(r), range(r,n)
hub = n

def trees(s):
    out = {}
    graphs = [nx.empty_graph(1)] if s == 1 else nx.nonisomorphic_trees(s)
    for G in graphs:
        colors = nx.bipartite.color(G)
        for flip in (0,1):
            c = {i:x^flip for i,x in colors.items()}
            a = sorted(i for i in G if not c[i])
            b = sorted(i for i in G if c[i])
            if max(len(a),len(b)) > r:
                continue
            def code(i,parent):
                return (c[i],tuple(sorted(code(j,i) for j in G[i] if j!=parent)))
            key = min(code(i,None) for i in G)
            out[key] = (len(a),len(b),tuple((i,j) for i,u in enumerate(a)
                        for j,v in enumerate(b) if G.has_edge(u,v)))
    return sorted(out.items())

T = {i:trees(i) for i in range(1,n+1)}
def parts(s,c,lo=1):
    if c == 0:
        if s == 0:
            yield ()
        return
    for x in range(lo,s//c+1):
        for rest in parts(s-x,c-1,x):
            yield (x,)+rest

catalog = {}
for components in (1,2,3):
    for sizes in parts(n,components):
        for ts in product(*(T[s] for s in sizes)):
            if sum(t[1][0] for t in ts) != r:
                continue
            ts = sorted(ts)
            key = tuple(t[0] for t in ts)
            if key in catalog:
                continue
            a,b,H = 0,r,[]
            for _,(na,nb,E) in ts:
                H.extend((a+i,b+j) for i,j in E)
                a,b = a+na,b+nb
            catalog[key] = tuple(sorted(H))
cases = sorted(catalog.values(),key=lambda H:(len(H),H))
print("r=6 color-preserving heavy forest classes:",dict(Counter(map(len,cases))),flush=True)

def classify(H,budget):
    pool = IDPool()
    var = pool.id
    F = []
    def atmost(xs,b):
        if b<0:
            F.append([])
        elif b<len(xs):
            F.extend(CardEnc.atmost(xs,bound=b,vpool=pool).clauses)
    def atleast(xs,b):
        atmost([-x for x in xs],len(xs)-b)
    def exact(xs,b):
        atmost(xs,b)
        atleast(xs,b)

    arcs = {(i,j):var(('arc',i,j)) for side in (A,B)
            for i in side for j in side if i!=j}
    back = {(i,j):var(('arc',i,j)) for i in B for j in A} if len(H)>9 else {}
    arcs.update(back)
    atmost(list(back.values()),len(H)-9)
    entry = {i:var(('entry',i)) for i in A}
    exit_ = {j:var(('exit',j)) for j in B}
    exact(list(entry.values()),3)
    exact(list(exit_.values()),3)
    for i in A:
        exact([entry[i]]+[d for (x,y),d in arcs.items() if y==i],3)
        lower = 4-sum(x==i for x,y in H)
        xs = [arcs[i,j] for j in A if i!=j]
        if len(H)==9:
            exact(xs,lower)
        else:
            atleast(xs,lower)
    for j in B:
        exact([exit_[j]]+[d for (x,y),d in arcs.items() if x==j],3)
        lower = 4-sum(y==j for x,y in H)
        xs = [arcs[i,j] for i in B if i!=j]
        if len(H)==9:
            exact(xs,lower)
        else:
            atleast(xs,lower)

    # In a valid expanded graph, a heavy separator can be chosen entirely
    # local: pristine copies simulate port-to-port excursions. Restore any
    # deleted port by cutting its unique local entry target or exit source
    # on the opposite side. An ordinary minimum separator still has size 2.
    # Encode its two fragments explicitly, and apply paper Lemma 2.1 to
    # edges with a common tail/head. The hub denotes all surviving ports.
    cuts = {}
    for u,v in H:
        L = [var(('L',u,v,i)) for i in range(n+1)]
        R = [var(('R',u,v,i)) for i in range(n+1)]
        S = [var(('S',u,v,i)) for i in range(n)]
        cuts[u,v] = (L,R)
        F.extend([[L[u]],[R[v]],[L[hub],R[hub]]])
        for i in range(n+1):
            F.append([-L[i],-R[i]])
        for i in range(n):
            F.extend([[L[i],R[i],S[i]],[-S[i],-L[i]],[-S[i],-R[i]]])
        atmost(S,2)
        for x,y in H:
            if (x,y)!=(u,v):
                F.append([-L[x],-R[y]])
        for (x,y),d in arcs.items():
            F.append([-d,-L[x],-R[y]])
        for i,d in entry.items():
            F.append([-d,-L[hub],-R[i]])
        for j,d in exit_.items():
            F.append([-d,-L[j],-R[hub]])
    for e,f in combinations(H,2):
        if e[0]==f[0] or e[1]==f[1]:
            side = int(e[0]==f[0])  # common tail: disjoint R; common head: disjoint L
            for x,y in zip(cuts[e][side],cuts[f][side]):
                F.append([-x,-y])

    # Necessary neighborhood inequalities for every local U. Generate
    # valid clauses only when a model violates one. Attachments are injective
    # on each side, so their unpaired port neighbors count distinctly.
    opts = [[[] for _ in range(n)] for _ in range(2)]
    fixed = [[0]*n for _ in range(2)]
    for x,y in H:
        fixed[0][x] |= 1<<y
        fixed[1][y] |= 1<<x
    for (x,y),d in arcs.items():
        opts[0][x].append((y,d))
        opts[1][y].append((x,d))
    for op,ports in zip(opts,(exit_,entry)):
        for i,d in ports.items():
            op[i].append((n+i,d))

    with Glucose4(bootstrap_with=F) as solver:
        while monotonic()<deadline:
            solver.conf_budget(budget)
            ans = solver.solve_limited()
            if ans is None:
                return "budget",None
            if not ans:
                return "UNSAT",None
            M = {v for v in solver.get_model() if v>0}
            clauses = set()
            for op,base in zip(opts,fixed):
                rows = [base[i] | sum(1<<j for j,d in op[i] if d in M)
                        for i in range(n)]
                hood = [0]*(1<<n)
                for U in range(1,1<<n):
                    bit = U & -U
                    hood[U] = hood[U^bit] | rows[bit.bit_length()-1]
                    boundary = hood[U] & ~U
                    if boundary.bit_count()<3:
                        V = U | boundary
                        clauses.add(tuple(sorted(d for i in range(n) if U>>i & 1
                                          for j,d in op[i] if not V>>j & 1)))
            if not clauses:
                obj = (sorted(list(H)+[e for e,d in arcs.items() if d in M]),
                       [i for i,d in entry.items() if d in M],
                       [i for i,d in exit_.items() if d in M])
                return "local survivor",obj
            for clause in clauses:
                solver.add_clause(list(clause))
    return "budget",None

status = {}
# Complete easy cases first; never count a timeout as an exclusion.
for budget in (1800,12000,50000):
    pending = [i for i in range(len(cases)) if status.get(i) in (None,"budget")]
    for i in pending:
        if monotonic()>=deadline:
            break
        result,obj = classify(cases[i],budget)
        status[i] = result
        if obj:
            print("EXPAND class",i,"heavy arcs",cases[i],
                  "internal arcs, entries, exits",obj,flush=True)
            break
    if obj or monotonic()>=deadline or not pending:
        break
print("r=6 results by (heavy edges,status):",
      sorted(Counter((len(H),status.get(i,"untested")) for i,H in enumerate(cases)).items()))
print("elapsed seconds",round(monotonic()-start,1),flush=True)
```
