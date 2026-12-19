```python
from itertools import combinations
from time import monotonic
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Check whether the fixed-g conclusion needs the minimal-counterexample
# assumption excluding empty footprints. If y is empty, z is nonempty,
# and yz is absent, any mixed edge bc of a component of H-T(z), with
# a in T(z) adjacent to b but not c, induces y-g-z-a-b-c. Thus each
# such component has a boundary vertex complete to it, and guards g,z
# let the third cop catch the robber. Enforce this necessary pair rule.
def search(K,d,seconds):
    n,g=23,22
    B=list(range(len(K)+1,14))
    Z=list(range(14,22))
    S=Solver(name="cadical195")
    S.add_clause([1])
    top=1
    def var():
        nonlocal top
        top+=1
        return top
    def cl(ls):
        a=set(ls)
        if 1 in a or any(-i in a for i in a): return
        a.discard(-1)
        S.add_clause(list(a))
    def cap(row,b):
        nonlocal top
        b-=row.count(1)
        vs=[v for v in row if v>1]
        if b<0: cl([])
        elif b<len(vs):
            e=CardEnc.atmost(vs,b,top_id=top,encoding=EncType.seqcounter)
            top=max(top,e.nv)
            S.append_formula(e.clauses)
    A=[[-1]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j==g: a=1 if i in Z else -1
        elif i==0 and j<14: a=1 if j in B else -1
        elif 1<=i<j<=len(K): a=1 if K.has_edge(i-1,j-1) else -1
        else: a=var()
        A[i][j]=A[j][i]=a
    for i in range(n):
        cap(A[i],8)
        if i<14: cap(A[i][:14],d)
    for c in nx.connected_components(K):
        cl(A[v+1][i] for v in c for i in B)
    active={z:var() for z in Z}
    for z in Z:
        cl([-active[z],*A[z][:14]])
        for i in range(14): cl([-A[z][i],active[z]])
    cl([-active[Z[0]]]);cl([active[Z[-1]]])
    for u,v in combinations(Z,2):
        cl([-active[u],active[v]])
        cl([active[u],-active[v],A[u][v]])
    # First compare the H entries of two entrance columns. Empty
    # footprints are then necessarily first in the lex-minimum labelling.
    for grp in [B,Z]:
        for i,j in combinations(grp,2):
            pre=1
            for v in range(n):
                if v in (i,j):continue
                a,b=A[i][v],A[j][v]
                if a==b:continue
                cl([-pre,-a,b])
                nxt=var()
                cl([-pre,-a,-b,nxt]);cl([-pre,a,b,nxt])
                pre=nxt
    for z in Z[:d]:cl([-A[0][z]])

    pairs=[(i,j,(-1 if j==i+1 else 1)) for i,j in combinations(range(6),2)]
    def cut(p):
        cl(s*A[p[i]][p[j]] for i,j,s in pairs)
    def seeds(free,images):
        imgs=[dict(zip(free,img)) for img in images]
        def dfs(p,left):
            if len(p)==6:
                if p[0]<p[-1] and all(v in p for v in free):
                    for im in imgs:cut([im.get(u,u) for u in p])
                return
            for v in left:
                if p and (A[p[-1]][v]==-1 or any(A[u][v]==1 for u in p[:-1])): continue
                dfs(p+[v],left-{v})
        dfs([],set(range(len(K)+1))|{g}|set(free))
    for group in (B,Z):
        seeds(group[:1],[(v,) for v in group])
        seeds(group[:2],combinations(group,2))
    seeds([B[0],Z[0]],[(v,w) for v in B for w in Z])

    def dismant(c):
        c=set(c)
        while len(c)>1:
            N={i:(set(K[i])|{i})&c for i in c}
            x=next((i for i in c if any(i!=j and N[i]<=N[j] for j in c)),None)
            if x is None:return False
            c.remove(x)
        return True
    hard=[c for c in nx.connected_components(K) if not dismant(c)]
    assert len(hard)==1
    def row(positions,region):
        E={}
        for r in region:
            if r in positions or any(A[p][r]==1 for p in positions): e=-1
            else:
                e=var()
                for p in positions:cl([-e,-A[p][r]])
            E[r]=e
        cl(E.values())
        F={}
        for r in region:
            opts=[E[r]]
            for t in region:
                a=A[r][t]
                if a==-1 or E[t]==-1:continue
                if a==1:opts.append(E[t]);continue
                w=var()
                cl([-w,a]);cl([-w,E[t]])
                opts.append(w)
            F[r]=var()
            cl([-F[r],*opts])
        return E,F
    C=sorted(v+1 for v in hard[0])
    R=range(14)
    move=[[1 if p==q else A[p][q] for q in range(n)] for p in range(n)]
    one=[row([p],C) for p in range(n)]
    for p in range(n):
        for i,a in enumerate(move[p]):
            if a!=-1:
                for r in C:cl([-one[p][0][r],-a,one[i][1][r]])
    two={}
    for p in range(n):
        for q in range(p,n):
            two[p,q]=two[q,p]=row((p,q),R)
    for i in range(n):
        for q in range(n):
            for r in R:
                m=var()
                for p,a in enumerate(move[i]):
                    e=two[p,q][0][r]
                    if e!=-1 and a!=-1:cl([-e,-a,m])
                for j,a in enumerate(move[q]):
                    if a!=-1:cl([-m,-a,two[i,j][1][r]])
    t0=monotonic(); models=0; cuts=0
    while monotonic()-t0<seconds:
        S.conf_budget(600)
        sat=S.solve_limited()
        if sat is None:continue
        if not sat:
            S.delete()
            return "UNSAT",models,cuts
        models+=1
        m=set(S.get_model())
        adj=[{v for v,l in enumerate(rr) if l in m} for rr in A]
        def dfs(p,left):
            if len(p)==6:
                if p[0]<p[-1]:yield p
                return
            for v in left&adj[p[-1]]:
                yield from dfs(p+[v],left-adj[p[-1]])
        bad=0
        for i in range(n):
            for p in dfs([i],set(range(n))-{i}):
                cut(p);bad+=1
        cuts+=bad
        if not bad:
            S.delete()
            return "FIXED-G SURVIVOR",sum(active[z] in m for z in Z),[sum(1<<v for v in rr) for rr in adj]
    S.delete()
    return "LIMIT",models,cuts

ids={7:[105,128,129],6:[268,311,312,427,428,441,448,558,564,565,571,573,577,579,581,723]}
atlas=nx.graph_atlas_g()
start=monotonic()
for d,ls in ids.items():
    c=Counter()
    for i in ls:
        if monotonic()-start>252:break
        result=search(atlas[i],d,8)
        c[result[0]]+=1
        print("some empty:",d,i,*result,flush=True)
    print("summary",d,dict(c),flush=True)
```
