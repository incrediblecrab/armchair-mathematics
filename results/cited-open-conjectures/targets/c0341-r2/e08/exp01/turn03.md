```python
from pathlib import Path
import os, sys, itertools as it, time, math
from fractions import Fraction
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool

print("previous modules in cwd:", [p.name for p in Path.cwd().glob("split_b5*.py")], flush=True)
E=sorted({tuple(sorted(e)) for e in [(i,(i+1)%5) for i in range(5)]+
          [(5,i) for i in range(1,5)]+[(6,i) for i in range(5)]+[(7,i) for i in (0,1,4,5)]})
G=nx.Graph(E)
autos=[tuple(E.index(tuple(sorted((g[u],g[v])))) for u,v in E)
       for g in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
B=np.array([[(s>>v)&1 for s in range(256)] for v in range(8)])
D=np.array([B[u]^B[v] for u,v in E])
A=[]; b=[]
for n in range(3,9):
    for vs in it.combinations(range(8),n):
        G0=G.subgraph(vs)
        if not (all(x==2 for v,x in G0.degree()) and nx.is_connected(G0)): continue
        ids=[i for i,(u,v) in enumerate(E) if u in vs and v in vs]
        for f in range(1,1<<n):
            if f.bit_count()%2==0: continue
            row=[0]*18
            for j,i in enumerate(ids): row[i]=1-2*(f>>j&1)
            A.append(row); b.append(f.bit_count()//2)
A=np.array(A); b=np.array(b)
drop=2*b[:,None]+A@D[:,:128]
assert np.min(drop)==0 and not (drop%2).any()

class Search:
    def __init__(self,k):
        self.k=k
        p=k+1
        self.s=ss=Solver(name="cadical195")
        add=ss.add_clause
        new=IDPool().id
        T=new(); add([T])
        self.x=x=[[new() for _ in range(p)] for e in E]
        for seq in x:
            for a,c in zip(seq,seq[1:]): add([-c,a])
        cache={}
        def total(terms):
            if terms in cache: return cache[terms]
            if len(terms)==1:
                i,z=terms[0]
                out=x[i] if z==1 else [-t for t in x[i][::-1]]
            else:
                h=len(terms)//2
                P,Q=total(terms[:h]),total(terms[h:])
                out=[new() for _ in range(min(p+4,len(P)+len(Q)))]
                for i in range(len(P)+1):
                    for j in range(len(Q)+1):
                        z=i+j
                        if 0<z<=len(out):
                            add(([-P[i-1]] if i else [])+([-Q[j-1]] if j else [])+[out[z-1]])
                        if z<len(out):
                            add(([P[i]] if i<len(P) else [])+([Q[j]] if j<len(Q) else [])+[-out[z]])
            cache[terms]=out
            return out
        sig=[]
        for a,b0 in zip(A,b):
            out=total(tuple((i,int(a[i])) for i in np.flatnonzero(a)))
            def ge(z): return T if z<=0 else out[z-1] if z<=len(out) else -T
            sig.append([ge(p-int(b0)+j) for j in (0,2,4)])
            add([sig[-1][0]])
        for col in drop.T:
            add([-sig[i][int(col[i])//2] for i in np.flatnonzero(col)])
        for pi in autos:
            eq=T
            for i,j in enumerate(pi):
                if i==j: continue
                for a,c in zip(x[i],x[j]):
                    add([-eq,-a,c])
                    n=new()
                    add([-eq,-a,-c,n]); add([-eq,a,c,n]); eq=n
    def label(self):
        pos=set(self.s.get_model())
        d=np.array([sum(v in pos for v in seq) for seq in self.x])
        slack=A@d+b*(2*self.k+3)
        assert np.min(slack)>=0 and np.all(np.any(slack[:,None]<drop,axis=0))
        return d

def witness(d,k):
    eq=np.vstack((np.ones(256,dtype=int),B))
    res=linprog(np.zeros(256),A_eq=eq,b_eq=[2*k+1]+[k]*8,
                A_ub=np.vstack((D,-D)),b_ub=np.r_[2*d,2-2*d],method="highs-ds")
    if not res.success: return None
    sol=[Fraction(float(x)).limit_denominator(100000) for x in res.x]
    den=math.lcm(*(x.denominator for x in sol))
    z=np.array([int(x*den) for x in sol],dtype=object)
    h=D@z
    assert min(z)>=0 and list(eq@z)==[den*(2*k+1)]+[den*k]*8
    assert np.all(h>=den*(2*d-2)) and np.all(h<=den*2*d)
    return den, h

start=time.monotonic()
for k in range(2,18):
    if time.monotonic()-start>235: break
    t=time.monotonic()
    P=Search(k); s=P.s; excluded=0; dens=[]; first=None
    for _ in range(16):
        s.conf_budget(1800)
        ans=s.solve_limited()
        if ans is not True: break
        d=P.label()
        if first is None: first=d.tolist()
        wh=witness(d,k)
        if wh is None:
            print("LP needs infeasibility check",k,d.tolist(),flush=True)
            break
        den,h=wh; dens.append(den)
        clause=[]
        for i,v in enumerate(h):
            lo=(int(v)+2*den-1)//(2*den)
            hi=int(v)//(2*den)+1
            if lo>0: clause.append(-P.x[i][lo-1])
            if hi<k+1: clause.append(P.x[i][hi])
        s.add_clause(clause); excluded+=1
    print("k",k,"first",first,"exact LP boxes",excluded,"dens",dens,
          "last SAT",ans,"conflicts",s.accum_stats()["conflicts"],
          "seconds",round(time.monotonic()-t,2),flush=True)
    s.delete()
```
