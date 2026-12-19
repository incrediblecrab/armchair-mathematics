```python
from collections import Counter
from itertools import combinations
from time import monotonic
import networkx as nx
from pysat.solvers import Cadical195

# Independent SAT replay on ALL forest shapes, including trees of order
# 8-10. No leaf-size bound, subtree-size bound, or search-node pruning.
def treecode(g, v, p):
    return "(" + "".join(sorted(treecode(g,w,v) for w in g[v] if w != p)) + ")"

trees = []
for n in range(1,11):
    seen = set()
    for g in ([nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)):
        for v in g:
            c = treecode(g,v,-1)
            if c in seen:
                continue
            seen.add(c)
            if any(g.degree(w)+(v==w)>4 for w in g):
                continue
            ds = nx.single_source_shortest_path_length(g,v)
            for color in (0,1):
                b = sum((d%2)^color for d in ds.values())
                if max(b,n-b)<=5:
                    trees.append((color,c,n-b,b))
trees.sort()
cases = []
def gen(i,a,b,ra,rb,L):
    if (a,b)==(5,5):
        if not ra+rb or rb<ra:
            return
        P = [-1]*10
        nxt = [0,5]
        for col,c,_,_ in L:
            stack = []
            for ch in c:
                if ch == ")":
                    stack.pop()
                else:
                    t = col^(len(stack)%2)
                    v = nxt[t]
                    nxt[t] += 1
                    if stack:
                        P[v] = stack[-1]
                    stack.append(v)
        cases.append(P)
        return
    for j in range(i,len(trees)):
        r,c,da,db = trees[j]
        if a+da<=5 and b+db<=5 and ra+1-r<=2 and rb+r<=2:
            gen(j,a+da,b+db,ra+1-r,rb+r,L+[trees[j]])
gen(0,0,0,0,0,[])
assert len(cases)==1189

def formula(P):
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(ls):
        if 1 not in ls:
            C.append([v for v in ls if v != -1])
    def atmost(ls,k):
        k -= ls.count(1)
        ls = [v for v in ls if abs(v)>1]
        if k<0:
            C.append([])
        elif k<len(ls):
            C.extend([[-v for v in ss] for ss in combinations(ls,k+1)])
    def exact(ls,k):
        atmost(ls,k)
        atmost([-v for v in ls],len(ls)-k)
    def either(ls):
        f = var()
        add([-f]+ls)
        for v in ls:
            add([f,-v])
        return f

    A,B = range(5),range(5,10)
    arcs = {}
    for i in range(10):
        p = P[i] if P[i]>=0 else 10
        arcs[(i,p) if i>=5 else (p,i)] = 1
    for i in range(11):
        for j in range(11):
            if i!=j and (i<5 or j in B):
                arcs[i,j] = var()
    for i in range(11):
        exact([v for (x,y),v in arcs.items() if x==i],3+(i in B))
        exact([v for (x,y),v in arcs.items() if y==i],3+(i in A))
    match = []
    for i in A:
        ls = [arcs[i,j] for j in B]
        atmost(ls,1)
        match.append(either(ls))
    for j in B:
        atmost([arcs[i,j] for i in A],1)
    exact(match,2)

    # Every same-class set must have >=3 external neighbors in its
    # low-degree direction. These cuts are unconditional, not witnesses.
    for group,rev in ((A,False),(B,True)):
        for k in range(2,6):
            for U in combinations(group,k):
                neigh = []
                for j in range(11):
                    if j in U:
                        continue
                    ls = [arcs.get((j,i) if rev else (i,j),-1) for i in U]
                    ls = [v for v in ls if v != -1]
                    if ls:
                        neigh.append(1 if 1 in ls else either(ls))
                atmost([-v for v in neigh],len(neigh)-3)

    F,S = {},{}
    for x,p in enumerate(P):
        if p<0:
            continue
        f = F[x] = [var() for _ in range(10)]+[-1]
        s = S[x] = [var() for _ in range(11)]
        add([f[x]])
        add([-f[p]])
        add([-s[p]])
        for i in range(11):
            add([-s[i],-f[i]])
        atmost(s,2)
        for (u,v),l in arcs.items():
            a,b = (u,v) if x>=5 else (v,u)
            if (a,b)!=(x,p):
                add([-f[a],-l,f[b],s[b]])
    for p in range(10):
        children = [x for x in F if P[x]==p]
        for x,y in combinations(children,2):
            for i in range(10):
                add([-F[x][i],-F[y][i]])
        if p in F:
            for x in children:
                for i in range(10):
                    add([-F[x][i],F[p][i],S[p][i]])
    return C,arcs

def solve(P,budget):
    C,arcs = formula(P)
    with Cadical195(bootstrap_with=C) as sol:
        for rnd in range(40):
            sol.conf_budget(budget)
            ok = sol.solve_limited()
            if ok is None:
                return "budget",rnd
            if not ok:
                return "UNSAT",rnd
            pos = set(v for v in sol.get_model() if v>0)
            rows = [0]*11
            for (u,v),l in arcs.items():
                if l in pos:
                    rows[u] |= 1<<v
            cuts = set()
            for a,b in combinations(range(11),2):
                live = 2047^(1<<a)^(1<<b)
                for i in range(11):
                    if not (live>>i)&1:
                        continue
                    reached = todo = 1<<i
                    while todo:
                        bit = todo&-todo
                        todo -= bit
                        new = rows[bit.bit_length()-1]&live&~reached
                        reached |= new
                        todo |= new
                    if reached!=live:
                        cuts.add((reached,live^reached))
            if not cuts:
                return ("FEASIBLE",rows)
            for U,W in cuts:
                ls = [l for (u,v),l in arcs.items() if (U>>u)&1 and (W>>v)&1]
                assert 1 not in ls
                sol.add_clause(ls)
    return "roundlimit",40

start = monotonic()
pending = list(range(len(cases)))
done = Counter()
for budget in (180,1200,6000):
    unresolved = []
    for at,i in enumerate(pending):
        if monotonic()-start>235:
            unresolved.extend(pending[at:])
            break
        status,r = solve(cases[i],budget)
        if status=="UNSAT":
            done[(cases[i][:5].count(-1),cases[i][5:].count(-1))] += 1
        else:
            unresolved.append(i)
            if status=="FEASIBLE":
                print("Projected relaxation feasible:",i,cases[i],r,flush=True)
                break
    pending = unresolved
    print("budget",budget,"UNSAT",sum(done.values()),"unresolved",len(pending),
          "seconds",round(monotonic()-start,1),flush=True)
    if not pending or monotonic()-start>235:
        break
print("UNSAT by (#T->A,#B->T):",sorted(done.items()))
print("unresolved indices" if len(pending)<=200 else "first 40 unresolved indices",
      pending if len(pending)<=200 else pending[:40])
```
