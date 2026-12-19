```python
import itertools, time, importlib.util
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

print("Canonical labellers:", {p:bool(importlib.util.find_spec(p)) for p in ("pynauty","igraph","rustworkx","sage")},flush=True)
def bits(s):
    while s:
        b=s&-s; yield b.bit_length()-1; s^=b
def adj(G):
    return [sum(1<<j for j in G[i]) for i in range(len(G))]
def path(A,l):
    def dfs(p,avail):
        if len(p)==l:
            if p[0]<p[-1]:yield p
        else:
            for j in bits(A[p[-1]]&avail):
                yield from dfs(p+(j,),avail&~(A[p[-1]]|1<<j))
    for i in range(len(A)):yield from dfs((i,),((1<<len(A))-1)^(1<<i))
def noncop(A):
    s=(1<<len(A))-1
    while True:
        i=next((i for i in bits(s) if any(not(A[i]&s&~(A[j]|1<<j)) for j in bits(A[i]&s))),None)
        if i is None:return any(A[j]&s for j in bits(s))
        s^=1<<i
def root_cases(d):
    return [G for G in nx.graph_atlas_g() if len(G)==13-d and
            max(map(int.bit_count,adj(G)))<=d and noncop(adj(G)) and
            not next(path(adj(G),6),None)]
def branch(B,d,deadline):
    n=14;b=len(B);S=list(range(b+1,n));vtx=range(n);pool=IDPool()
    one=pool.id("1");C=[[one]];gates={}
    def add(*ls):
        if one in ls:return
        z=set(ls);z.discard(-one)
        if not any(-l in z for l in z):C.append(list(z))
    def both(a,b):
        if a==one or a==b:return b
        if b==one:return a
        if a==-one or b==-one or a==-b:return -one
        k=tuple(sorted((a,b)))
        if k not in gates:
            t=pool.id();gates[k]=t;add(-t,a);add(-t,b);add(t,-a,-b)
        return gates[k]
    X=[[one]*n for _ in vtx];vs=[]
    for i in vtx:
        for j in range(i):
            if j==0:a=one if i in S else -one
            elif i<=b:a=one if B.has_edge(i-1,j-1) else -one
            else:a=pool.id();vs.append(a)
            X[i][j]=X[j][i]=a
    for i in vtx:
        row=X[i][:i]+X[i][i+1:]
        free=[a for a in row if abs(a)!=one];cap=d-row.count(one)
        if len(free)>cap:C.extend(CardEnc.atmost(free,cap,vpool=pool,encoding=EncType.seqcounter).clauses)
        for j in vtx:
            if i!=j:add(*(both(X[i][k],-X[j][k]) for k in vtx if k!=i and k!=j))
    # Lex minimum includes sorting by rows of B, then by the variable edges.
    for i,j in itertools.combinations(S,2):
        t=one
        for k in vtx:
            if k in (i,j):continue
            a,z=X[i][k],X[j][k]
            if a==z:continue
            add(-t,-a,z)
            h=pool.id();add(-t,a,z,h);add(-t,-a,-z,h);t=h
    # Automorphisms of the small fixed graph B are independent of S.
    # Require lex minimality under generators or full group if small.
    for pi in itertools.islice(nx.algorithms.isomorphism.GraphMatcher(B,B).isomorphisms_iter(),100):
        t=one
        for i in range(b):
            if i==pi[i]:continue
            for j in S:
                a,z=X[i+1][j],X[pi[i]+1][j]
                add(-t,-a,z);h=pool.id();add(-t,a,z,h);add(-t,-a,-z,h);t=h
    pairs=list(itertools.combinations_with_replacement(vtx,2))
    W={};P={};Z={}
    for i,j in pairs:
        row=[]
        for r in vtx:
            w=-one
            if one not in (X[i][r],X[j][r]):
                w=pool.id();add(-w,-X[i][r]);add(-w,-X[j][r]);row.append(w)
            W[i,j,r]=W[j,i,r]=w
        add(*row)
    for i,j in pairs:
        for r in vtx:
            p=pool.id();P[i,j,r]=P[j,i,r]=p
            add(-p,*(both(X[r][s],W[i,j,s]) for s in vtx))
    for a,j,r in itertools.product(vtx,repeat=3):
        z=pool.id();Z[a,j,r]=z
        for t in vtx:add(-z,-X[j][t],P[a,t,r])
    for i,j in pairs:
        for r in vtx:
            w=W[i,j,r]
            if w!=-one:
                for a in vtx:add(-w,-X[i][a],Z[a,j,r])
    # Generate path obstructions once per placement of fixed vertices
    # and substitute the labels of the remaining (symmetric) vertices.
    import math
    for q in range(max(3,6-d),min(b+1,6)+1):
        for fixed in itertools.combinations(range(b+1),q):
            k=6-q;sample=tuple(S[:k]);template=[]
            for p in itertools.permutations(fixed+sample):
                if p.index(fixed[0])>p.index(fixed[1]):continue
                ls=[];ok=True
                for l,m in itertools.combinations(range(6),2):
                    i,j=p[l],p[m];sgn=-1 if m==l+1 else 1
                    z=sgn*X[i][j]
                    if z==one:ok=False;break
                    if z!=-one:ls.append((i,j,sgn))
                if ok:template.append(ls)
            if not template:continue
            for img in itertools.combinations(S,k):
                rename=dict(zip(sample,img))
                for ls in template:
                    C.append([sgn*X[rename.get(i,i)][rename.get(j,j)] for i,j,sgn in ls])
    ans=[];hits=0
    with Solver(name="cadical195",bootstrap_with=C) as sol:
        while time.monotonic()<deadline:
            sol.conf_budget(3000);z=sol.solve_limited()
            if z is None:continue
            if not z:return True,ans,hits
            T=set(sol.get_model())
            A=[sum(1<<j for j in vtx if i!=j and X[i][j] in T) for i in vtx]
            ps=list(path(A,6))
            if ps:
                hits+=1
                for p in ps:
                    sol.add_clause([(-1 if m==l+1 else 1)*X[p[l]][p[m]]
                                    for l,m in itertools.combinations(range(6),2)])
                continue
            G=nx.empty_graph(n)
            G.add_edges_from((i,j) for i in vtx for j in bits(A[i]) if j<i)
            if nx.is_connected(G) and not any(nx.is_isomorphic(G,F) for F in ans):
                ans.append(G)
                print("representative",d,nx.to_graph6_bytes(B,header=False).strip(),
                      nx.to_graph6_bytes(G,header=False).strip(),flush=True)
            sol.add_clause([-x if x in T else x for x in vs])
    return False,ans,hits

start=time.monotonic()
for d in (9,8,7):
    cases=root_cases(d);counts=Counter();gs=[];incomplete=[]
    for i,B in enumerate(cases):
        if time.monotonic()>start+245:break
        done,found,hits=branch(B,d,min(start+250,time.monotonic()+12))
        counts["cases"]+=1;counts["exhausted"]+=done;counts["P6 models"]+=hits
        if not done:incomplete.append(i)
        for G in found:
            if not any(nx.is_isomorphic(G,F) for F in gs):gs.append(G)
    print("degree",d,"cases total",len(cases),dict(counts),"incomplete indices",incomplete,
          "distinct",len(gs),"elapsed",round(time.monotonic()-start,1),flush=True)
```
