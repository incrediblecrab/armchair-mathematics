```python
import itertools as I, time
from collections import defaultdict
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

pending = "Fhc?G Fh_gG FLJK? FhEIG FhEK_ FhdW_ Fhd[? FhUk? FhdM? FhdU? FpUK_ FlO[O FlgGg FhcYG FhELO FlMi? FlUk? F]MIO FMohg FlBHo FhUk_ Flg[g FlUj? FlhWo FLNMO Frq_w Floxo FreRW".split()
R=range(15); J=range(7); T=range(8,15)
def bits(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z
def add(a,x):
    return [v|(((x>>i)&1)<<len(a)) for i,v in enumerate(a)]+[x]
def paths(a):
    def go(t,free):
        if len(t)==6:
            if t[0]<t[-1]:yield t
            return
        i=t[-1]
        for j in bits(free&a[i]):
            yield from go(t+(j,),free&~(a[i]|1<<j))
    for i in range(len(a)):
        yield from go((i,),((1<<len(a))-1)^(1<<i))
def one(a,H):
    N=[v|1<<i for i,v in enumerate(a)]
    S=[H&~v for v in N]
    while all(S):
        D=[]
        for z in S:
            v=z
            for i in bits(z):v|=a[i]
            D.append(v)
        U=[]
        for i,z in enumerate(S):
            for j in bits(N[i]):z&=D[j]
            U.append(z)
        if U==S:return S
        S=U
    return None

class Form:
    def __init__(self):self.n=1;self.cs=[[1]]
    def var(self):self.n+=1;return self.n
    def cl(self,*ls):
        if 1 in ls:return
        s={x for x in ls if x!=-1}
        if not any(-x in s for x in s):self.cs.append(list(s))
    def both(self,x,y):
        if -1 in (x,y) or x==-y:return -1
        if x==1 or y==x:return y
        if y==1:return x
        z=self.var();self.cs.extend([[-z,x],[-z,y],[z,-x,-y]]);return z

reps=defaultdict(list)
def accept(a):
    g=nx.Graph();g.add_nodes_from(R)
    g.add_edges_from((i,j) for i in R for j in range(i) if a[i]>>j&1)
    assert nx.is_connected(g)
    bucket=reps[tuple(sorted(v.bit_count() for v in a))]
    if not any(nx.is_isomorphic(g,h) for h in bucket):
        bucket.append(g)
        print("CORE",nx.to_graph6_bytes(g,header=False).strip().decode(),flush=True)

def job(code,seconds,outer):
    jg=nx.from_graph6_bytes(code.encode());a=[sum(1<<j for j in jg[i]) for i in J]
    comps=[sum(1<<i for i in c) for c in nx.connected_components(jg)]
    H,=[c for c in comps if one(a,c)]
    f=Form();E=[[1]*15 for i in R]
    for j in R:
        for i in range(j):
            e=((1 if a[i]>>j&1 else -1) if j<7 else -1 if j==7 else 1 if i==7 else f.var())
            E[i][j]=E[j][i]=e
    for i in R:
        row=[E[i][j] for j in R if i!=j];xs=[x for x in row if x>1];k=7-row.count(1)
        if k<len(xs):
            cc=CardEnc.atmost(xs,bound=k,top_id=f.n,encoding=EncType.seqcounter)
            f.n=max(f.n,cc.nv);f.cs.extend(cc.clauses)
    for c in comps:f.cl(*(E[i][j] for i in bits(c) for j in T))
    Z={};base=a+[0]
    for x in range(1,127):
        B=add(base,x|128)
        if next(paths(B),None) is None:
            v=one(B,H)
            if v:Z[x]=v
    P={(i,x):f.var() for i in T for x in Z}
    for i in T:
        f.cl(*(P[i,x] for x in Z))
        for x in Z:
            for j in J:f.cl(-P[i,x],E[i][j] if x>>j&1 else -E[i][j])
    for i,j in zip(T,list(T)[1:]):
        eq=1
        for t in list(reversed(J))+[u for u in T if u not in (i,j)]:
            x,y=E[i][t],E[j][t]
            f.cl(-eq,-x,y);z=f.var();f.cl(-eq,x,y,z);f.cl(-eq,-x,-y,z);eq=z
    for p in nx.algorithms.isomorphism.GraphMatcher(jg,jg).isomorphisms_iter():
        mp={x:sum(1<<p[j] for j in bits(x)) for x in Z}
        if all(x==y for x,y in mp.items()):continue
        eq=1
        for i in T:
            nxt=f.var()
            for x,y in mp.items():
                if x>y:f.cl(-eq,-P[i,x])
                elif x==y:f.cl(-eq,-P[i,x],nxt)
            eq=nxt
    for i,j in I.permutations(R,2):
        f.cl(*(f.both(E[i][r],-E[j][r]) for r in R if r not in (i,j)))

    S={};Q={};L={}
    for i,j in I.combinations_with_replacement(R,2):
        ss=[]
        for r in R:
            z=(-1 if 1 in (E[i][r],E[j][r]) or
               (7 in (i,j) and not (H>>r&1)) else f.var())
            S[i,j,r]=S[j,i,r]=z;ss.append(z)
            if z!=-1:f.cl(-z,-E[i][r]);f.cl(-z,-E[j][r])
        f.cl(*ss)
        for r in R:
            q=f.var();Q[i,j,r]=Q[j,i,r]=q
            f.cl(-q,*(f.both(E[r][v],S[i,j,v]) for v in R))
    for i,j,r in I.product(R,repeat=3):
        l=L[i,j,r]=f.var()
        for v in R:
            if E[j][v]!=-1:f.cl(-l,-E[j][v],Q[i,v,r])
    for i,j in I.combinations_with_replacement(R,2):
        for r in R:
            z=S[i,j,r]
            if z!=-1:
                for v in R:
                    if E[i][v]!=-1:f.cl(-z,-E[i][v],L[v,j,r])

    for x,U in Z.items():
        for i in T:
            for k,states in enumerate(U):
                for r in bits(H&~states):
                    f.cl(-P[i,x],-S[7,i if k==8 else k,r])

    for x in Z:
        B=add(base,x|128)
        allowed=[[],[]]
        for y in Z:
            if y<x:continue
            for e in (0,1):
                G=add(B,y|128|(e<<8))
                if (max(v.bit_count() for v in G)<=7 and next(paths(G),None) is None
                    and one(G,H)):allowed[e].append(y)
        for e,ys in enumerate(allowed):
            if len(ys)==sum(y>=x for y in Z):continue
            for i,j in I.combinations(T,2):
                f.cl(-P[i,x],-E[i][j] if e else E[i][j],*(P[j,y] for y in ys))

    # Break any P6 with exactly three attachments before a model is reached.
    # A P6 cannot use w together with three of its neighbors.
    triples=list(I.combinations(T,3))
    orders=[t for t in I.permutations(range(6)) if t[0]<t[-1]]
    for orig in I.combinations(J,3):
        for t in orders:
            pos=[t.index(i) for i in range(6)]
            if any((abs(pos[i]-pos[j])==1)!=bool(a[orig[i]]>>orig[j]&1)
                   for i,j in ((0,1),(0,2),(1,2))):continue
            spec=[(i,j,(-1 if abs(pos[i]-pos[j])==1 else 1)) for j in range(3,6) for i in range(j)]
            for tri in triples:
                ids=orig+tri
                f.cs.append([sign*E[ids[i]][ids[j]] for i,j,sign in spec])

    hit=bad=0;end=min(outer,time.monotonic()+seconds)
    with Solver(name="cadical195",bootstrap_with=f.cs) as sol:
        while time.monotonic()<end:
            sol.conf_budget(600)
            z=sol.solve_limited()
            if z is None:continue
            if not z:return True,hit,bad
            model=set(sol.get_model())
            A=[sum(1<<j for j in R if j!=i and E[i][j] in model) for i in R]
            cuts=set()
            for t in paths(A):
                cuts.add(frozenset((-E[t[i]][t[j]] if j==i+1 else E[t[i]][t[j]])
                    for j in range(6) for i in range(j) if E[t[i]][t[j]]>1))
            if cuts:
                for cut in cuts:sol.add_clause(list(cut))
                bad+=1
            else:
                accept(A);hit+=1
                sol.add_clause([(-E[i][j] if A[i]>>j&1 else E[i][j])
                                for i in T for j in range(i) if j!=7])
    return False,hit,bad

deadline=time.monotonic()+270
left=[];total=bad=0
for n,c in enumerate(pending):
    if time.monotonic()>deadline-5:left.extend(pending[n:]);break
    z,h,q=job(c,5.5,deadline);total+=h;bad+=q
    if not z:left.append(c)
    print("seed",c,"exhausted",z,"labeled hits",h,"path-cut batches",q,flush=True)
print("remaining",len(left)," ".join(left),"labeled hits",total,"path-cut batches",bad,
      "new-run nonisomorphic",sum(map(len,reps.values())),flush=True)
```
