```python
import itertools as I, time, threading
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

def bits(x):
    while x:
        t=x&-x
        yield t.bit_length()-1
        x^=t

def adj(g):
    return [sum(1<<j for j in g[i]) for i in range(len(g))]

def add(a,x):
    return [v|(((x>>i)&1)<<len(a)) for i,v in enumerate(a)]+[x]

def paths(a,k):
    def go(t,free):
        if len(t)==k:
            if t[0]<t[-1]:yield t
            return
        i=t[-1]
        for j in bits(a[i]&free):
            yield from go(t+(j,),free&~(a[i]|1<<j))
    for i in range(len(a)):
        yield from go((i,),((1<<len(a))-1)^(1<<i))

def evade1(a,F):
    N=[v|1<<i for i,v in enumerate(a)]
    S=[F&~z for z in N]
    while all(S):
        D=[]
        for z in S:
            v=z
            for i in bits(z):v|=a[i]
            D.append(v)
        T=[]
        for i,z in enumerate(S):
            for j in bits(N[i]):z&=D[j]
            T.append(z)
        if T==S:return True
        S=T
    return False

class Form:
    def __init__(self):
        self.n=1;self.cs=[[1]]
    def var(self):
        self.n+=1;return self.n
    def cl(self,*ls):
        if 1 in ls:return
        s={x for x in ls if x!=-1}
        if not any(-x in s for x in s):self.cs.append(list(s))
    def both(self,x,y):
        if x==-1 or y==-1 or x==-y:return -1
        if x==1 or y==x:return y
        if y==1:return x
        z=self.var()
        self.cs.extend([[-z,x],[-z,y],[z,-x,-y]])
        return z
    def atmost(self,ls,k):
        k-=ls.count(1);v=[x for x in ls if x not in (-1,1)]
        if k<0:self.cs.append([])
        elif k<len(v):
            c=CardEnc.atmost(v,bound=k,top_id=self.n,encoding=EncType.seqcounter)
            self.n=max(self.n,c.nv);self.cs.extend(c.clauses)

def solve(code,limit):
    J=nx.from_graph6_bytes(code.encode());a=adj(J)
    comps=[sum(1<<i for i in c) for c in nx.connected_components(J)]
    H,=[c for c in comps if evade1(a,c)]
    J7=list(range(7));T=list(range(9,16));Y=list(range(16,23))
    R=list(range(23))
    masks=[x for x in range(1,127)
           if (lambda p:next(paths(p,6),None) is None and evade1(p,H))(add(a+[0],x|128))]
    base=a+[0]
    f=Form();E=[[1 if i==j else -1 for j in R] for i in R]
    for j in R:
        for i in range(j):
            if j<7:e=1 if a[i]>>j&1 else -1
            elif j<9:e=-1
            elif i==7:e=1 if j in T else -1
            elif i==8:e=1 if j in Y else -1
            else:e=f.var()
            E[i][j]=E[j][i]=e
    P={i:{x:f.var() for x in masks} for i in T+Y}
    for i in T+Y:
        f.cl(*P[i].values())
        for x,z in P[i].items():
            for j in J7:f.cl(-z,E[i][j] if x>>j&1 else -E[i][j])
    for i in R:f.atmost([E[i][j] for j in R if i!=j],7)
    f.atmost([E[i][j] for i in J7 for j in T],sum(7-v.bit_count() for v in a)//2)
    for side in (T,Y):
        for c in comps:f.cl(*(E[i][j] for i in bits(c) for j in side))
        for i,j in zip(side,side[1:]):
            equal=1
            for k in list(reversed(J7))+[k for k in T+Y if k not in (i,j)]:
                x,y=E[i][k],E[j][k]
                f.cl(-equal,-x,y)
                e=f.var()
                f.cl(-equal,x,y,e);f.cl(-equal,-x,-y,e)
                equal=e
    # In each residual core, no fold, and no dominating pair.
    for side,w in ((T,7),(Y,8)):
        rc=J7+[w]+side
        for i,j in I.permutations(rc,2):
            f.cl(*(f.both(E[i][r],-E[j][r]) for r in rc if r!=i and r!=j))
        for i,j in I.combinations_with_replacement(rc,2):
            loc=list(bits(H)) if w in (i,j) else rc
            f.cl(*(f.both(-E[i][r],-E[j][r]) for r in loc))
    # Pin all one- and two-attachment path and confined one-cop obstructions.
    for x in masks:
        z=add(base,x|128)
        for y in masks:
            for e in (0,1):
                within=add(z,y|128|(e<<8))
                across=add(z+[0],y|512|(e<<8))
                for same,g in ((True,within),(False,across)):
                    if max(v.bit_count() for v in g)<=7 and next(paths(g,6),None) is None and evade1(g,H):continue
                    pairs=(I.chain(I.combinations(T,2),I.combinations(Y,2)) if same else I.product(T,Y))
                    for i,j in pairs:
                        f.cl(-P[i][x],-P[j][y],-E[i][j] if e else E[i][j])
    # Exact two-mobile-cop evasion within each core, including opening both
    # mobile cops on the same vertex. When a mobile cop occupies its center,
    # only the hard component can contain a winning robber position.
    for side,w in ((T,7),(Y,8)):
        rc=J7+[w]+side
        S={};Q={};L={}
        for i,j in I.combinations_with_replacement(rc,2):
            ss=[]
            for r in rc:
                z=(-1 if 1 in (E[i][r],E[j][r]) or
                   (w in (i,j) and not (H>>r&1)) else f.var())
                S[i,j,r]=S[j,i,r]=z;ss.append(z)
                if z!=-1:f.cl(-z,-E[i][r]);f.cl(-z,-E[j][r])
            f.cl(*ss)
            for r in rc:
                q=f.var();Q[i,j,r]=Q[j,i,r]=q
                f.cl(-q,*(f.both(E[r][v],S[i,j,v]) for v in rc))
        for i,j,r in I.product(rc,repeat=3):
            l=L[i,j,r]=f.var()
            for v in rc:
                if E[j][v]!=-1:f.cl(-l,-E[j][v],Q[i,v,r])
        for i,j in I.combinations_with_replacement(rc,2):
            for r in rc:
                z=S[i,j,r]
                if z!=-1:
                    for v in rc:
                        if E[i][v]!=-1:f.cl(-z,-E[i][v],L[v,j,r])
    start=time.monotonic();end=start+limit
    visits=cuts=0
    with Solver(name="cadical195",bootstrap_with=f.cs) as sol:
        while time.monotonic()<end:
            sol.conf_budget(1800)
            q=sol.solve_limited()
            if q is None:continue
            if not q:
                return "EXHAUSTED",len(masks),visits,cuts,round(time.monotonic()-start,2)
            visits+=1
            model=set(sol.get_model())
            G=[sum(1<<j for j in R if j!=i and E[i][j] in model) for i in R]
            new=set()
            for t in paths(G,6):
                z=frozenset(-E[t[i]][t[j]] if j==i+1 else E[t[i]][t[j]]
                            for j in range(6) for i in range(j))
                assert 1 not in z
                new.add(z-{-1})
            if not new:
                g=nx.Graph()
                g.add_nodes_from(R)
                g.add_edges_from((i,j) for i in R for j in bits(G[i]) if j<i)
                return "P6-FREE COMPLETION, GAME UNTESTED",nx.to_graph6_bytes(g,header=False).strip().decode(),visits,cuts
            for c in new:sol.add_clause(list(c))
            cuts+=len(new)
    return "PENDING",len(masks),visits,cuts,round(time.monotonic()-start,2)

for s in ('FLg?G','F`__g','Fhc?G','Fgog_','FFw?G','F`o_g','Ffw?G'):
    print(s,solve(s,25),flush=True)
```
