```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from time import monotonic

def dismant(K):
    K = K.copy()
    while len(K)>1:
        N = {i:set(K[i])|{i} for i in K}
        x = next((i for i in K if any(i!=j and N[i]<=N[j] for j in K)),None)
        if x is None: return False
        K.remove_node(x)
    return True

def paths(ns):
    def go(p,avail):
        if len(p)==6:
            if p[0]<p[-1]: yield tuple(p)
            return
        for v in ns[p[-1]] & avail:
            yield from go(p+[v],avail-ns[p[-1]])
    for i in range(len(ns)):
        yield from go([i],set(range(len(ns)))-{i})

def test(K,d,limit):
    k = len(K)
    n = 16
    h,z,g = 0,14,15
    B = list(range(k+1,14))
    S = Solver(name='cadical195')
    top = 1
    S.add_clause([1])
    def var():
        nonlocal top
        top += 1
        return top
    def cl(*args):
        ls = set(args)
        if 1 in ls or any(-i in ls for i in ls): return
        ls.discard(-1)
        S.add_clause(list(ls))
    A = [[-1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j==g: a = 1 if i==z else -1
        elif i==0 and j<14: a = 1 if j in B else -1
        elif i==0 and d==8: a = -1
        elif 1<=i<j<=k: a = 1 if K.has_edge(i-1,j-1) else -1
        else: a = var()
        A[i][j] = A[j][i] = a
    def cap(row,b):
        nonlocal top
        b -= row.count(1)
        vs = [v for v in row if v>1]
        if b<0: cl()
        elif b<len(vs):
            enc = CardEnc.atmost(vs,b,top_id=top,encoding=EncType.seqcounter)
            top = max(top,enc.nv)
            S.append_formula(enc.clauses)
    for i in range(n):
        cap(A[i],8)
        if i<14: cap(A[i][:14],d)
    cl(*A[z][:14])
    cs = list(nx.connected_components(K))
    for c in cs: cl(*(A[u+1][v] for u in c for v in B))
    for i,j in combinations(B,2):
        pre = 1
        for t in range(n):
            if t==i or t==j: continue
            a,b = A[t][i],A[t][j]
            if a==b: continue
            cl(-pre,-a,b)
            nxt = var()
            cl(-pre,-a,-b,nxt); cl(-pre,a,b,nxt)
            pre = nxt
    # Pattern-generalized P6 clauses on at most two free vertices.
    # Instantiate only distinct edge clauses, not all oriented paths.
    core = [0,*range(1,k+1),g]
    def forbid(p):
        cl(*((-1 if j==i+1 else 1)*A[p[i]][p[j]] for i,j in combinations(range(6),2)))
    def seed(free):
        nodes = core+list(free)
        def dfs(p,left,used):
            if len(p)==6:
                if used==len(free) and p[0]<p[-1]: forbid(p)
                return
            for v in left:
                if p and (A[p[-1]][v]==-1 or any(A[u][v]==1 for u in p[:-1])): continue
                dfs(p+[v],left-{v},used+(v in free))
        dfs([],set(nodes),0)
    # Use interchangeability to expand templates rather than re-running DFS.
    def templates(free,images):
        nodes = core+list(free)
        def dfs(p,left):
            if len(p)==6:
                if p[0]>=p[-1] or not all(v in p for v in free): return
                for image in images:
                    mp = dict(zip(free,image))
                    forbid([mp.get(u,u) for u in p])
                return
            for v in left:
                if p and (A[p[-1]][v]==-1 or any(A[u][v]==1 for u in p[:-1])): continue
                dfs(p+[v],left-{v})
        dfs([],set(nodes))
    templates([B[0]],[(v,) for v in B])
    templates([z],[(z,)])
    templates(B[:2],list(combinations(B,2)))
    templates([B[0],z],[(v,z) for v in B])

    # Exact obstruction when h is fixed: the one remaining mobile cop
    # has to fail on the unique nondismantlable component of H-N[h].
    hard = [sorted(v+1 for v in c) for c in cs if not dismant(K.subgraph(c))]
    assert len(hard)==1
    C = hard[0]
    E = {(p,r):(-1 if p==r or A[p][r]==1 else var()) for p in range(n) for r in C}
    F = {}
    for p in range(n):
        cl(*(E[p,r] for r in C))
        for r in C:
            cl(-E[p,r],-A[p][r])
            F[p,r] = var()
            cl(-F[p,r],*(E[p,t] for t in C if t==r or A[r][t]==1))
    for p in range(n):
        for i in range(n):
            a = 1 if i==p else A[p][i]
            if a!=-1:
                for r in C: cl(-E[p,r],-a,F[i,r])

    # Full two-mobile evasion on H with only one entrance present.
    E,F = {},{}
    for p in range(n):
        for q in range(p,n):
            row=[]
            for r in range(14):
                e = -1 if r in (p,q) or 1 in (A[p][r],A[q][r]) else var()
                E[p,q,r]=E[q,p,r]=e
                cl(-e,-A[p][r]); cl(-e,-A[q][r])
                row.append(e)
            cl(*row)
            for r in range(14):
                opts=[row[r]]
                for t in range(14):
                    a=A[t][r]
                    if a==-1 or row[t]==-1: continue
                    if a==1: opts.append(row[t])
                    else:
                        w=var()
                        cl(-w,a); cl(-w,row[t]); opts.append(w)
                f=var()
                F[p,q,r]=F[q,p,r]=f
                cl(-f,*opts)
    for i in range(n):
        for q in range(n):
            for r in range(14):
                m=var()
                for p in range(n):
                    a = 1 if i==p else A[p][i]
                    if a!=-1 and E[p,q,r]!=-1: cl(-E[p,q,r],-a,m)
                for j in range(n):
                    a = 1 if j==q else A[q][j]
                    if a!=-1: cl(-m,-a,F[i,j,r])
    start=monotonic()
    models=0
    while monotonic()-start<limit:
        S.conf_budget(600)
        sat=S.solve_limited()
        if sat is None: continue
        if not sat:
            S.delete()
            return "UNSAT",models
        truth=set(S.get_model())
        ns=[{j for j,a in enumerate(row) if a in truth} for row in A]
        ps=list(paths(ns))
        models+=1
        if not ps:
            S.delete()
            return "MODEL",[sum(1<<j for j in row) for row in ns]
        for p in ps: forbid(p)
    S.delete()
    return "LIMIT",models

atlas=nx.graph_atlas_g()
start=monotonic()
for d in (7,6):
    groups=Counter()
    for i,K in enumerate(atlas):
        if len(K)!=13-d or all(dismant(K.subgraph(c)) for c in nx.connected_components(K)):continue
        if next(paths([set(K[j]) for j in range(len(K))]),None) is not None:
            groups["P6"]+=1
            continue
        if monotonic()-start>252: break
        t=monotonic()
        result=test(K,d,2.4 if d==7 else 1.2)
        groups[result[0]]+=1
        print("d,K",d,i,*result,"sec",round(monotonic()-t,2),flush=True)
    print("summary",d,dict(groups),flush=True)
``
