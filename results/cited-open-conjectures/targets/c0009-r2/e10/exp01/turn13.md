```python
import itertools as it
import time
from collections import Counter
from math import comb

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153

# Extend the equality computation to positive slack. A single SAT
# cardinality constraint covers both boundary-rank deficits and the
# number of red cells that fail the equality-case swap rule. A red cell
# counted just once may actually consume several units; this relaxation
# is safe because the ordinary rank recurrence is also encoded exactly.
start = time.monotonic()
cores = [
    [(0,3),(0,4),(0,5),(0,6),(1,3),(1,5),(1,7),(2,3),(2,4),(2,8),(4,7),(5,8),(6,7),(6,8)],
    [(0,4),(0,5),(0,6),(0,7),(1,4),(1,6),(1,8),(2,4),(2,5),(2,9),(3,4),(3,8),(3,9),(5,8),(6,9),(7,8),(7,9)],
    [(0,3),(0,4),(0,5),(1,3),(1,4),(1,6),(2,3),(2,6),(2,7),(4,7),(5,6),(5,7)]]

def comp(n,k):
    for cuts in it.combinations(range(1,n),k-1):
        yield tuple(b-a for a,b in zip((0,)+cuts,cuts+(n,)))

def catalogue(es):
    g=nx.Graph(es);s=len(g)
    adj=nx.to_numpy_array(g,nodelist=range(s),dtype=np.int16)
    qs=list(nx.find_cliques(nx.complement(g)))
    aut=[tuple(f[i] for i in range(s)) for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    seen=set();rows=set()
    for u,v in es:
        if tuple(sorted((u,v))) in seen:continue
        seen.update(tuple(sorted((f[u],f[v]))) for f in aut)
        A,B=tuple(sorted(g[u])),tuple(sorted(g[v]))
        T=tuple(sorted(set(g)-set(A)-set(B)))
        if not 1<=len(T)<=2:continue
        wb=np.array(list(comp(13,len(B))),np.int16)
        weights=np.zeros((len(wb),s),np.int16);weights[:,B]=wb
        for a,t in it.product(comp(13,len(A)),comp(6,len(T))):
            weights[:,A],weights[:,T]=a,t
            d=weights@adj
            ee=(weights*d).sum(1)//2
            ok=((ee==191)|(ee==192))&(d.max(1)<=13)
            for q in qs:ok&=weights[:,q].sum(1)<=13
            for w in weights[ok].tolist():
                rows.add(min(tuple(w[j] for j in f) for f in aut))
    return sorted(rows)

def exact(p,es):
    es={tuple(sorted(q)) for q in es};n=len(p)
    blue={(i,j) for i,j in it.combinations(range(n),2) if tuple(sorted((p[i],p[j]))) in es}
    l,r={},{}
    for d in range(n):
        for i in range(n-d):
            j=i+d
            if not d:l[i,j]=r[i,j]=1;continue
            x,y=r[i,j-1],l[i+1,j]
            l[i,j],r[i,j]=(y,x) if (i,j) in blue else (max(y,x+1),max(x,y+1))
    return max(l.values()),max(r.values()),blue

class Model:
    def var(self):
        self.nv+=1
        return self.nv
    def add(self,*lits):
        if 1 in lits:return
        z=set(lits)-{-1}
        if not any(-p in z for p in z):self.sol.add_clause(sorted(z))
    def __init__(self,n,k,s,es,slack):
        self.nv=1;self.sol=Cadical153();self.sol.add_clause([1])
        self.x=x=[[self.var() for t in range(s)] for i in range(n)]
        es={tuple(sorted(q)) for q in es}
        for row in x:
            self.add(*row)
            for a,b in it.combinations(row,2):self.add(-a,-b)
        self.count=[]
        for t in range(s):
            prev=[]
            for row in x:
                nxt=[]
                for j in range(len(prev)+1):
                    a=prev[j] if j<len(prev) else -1
                    b=prev[j-1] if j else 1
                    o=self.var()
                    self.add(-a,o);self.add(-b,-row[t],o)
                    self.add(-o,a,b);self.add(-o,a,row[t]);nxt.append(o)
                prev=nxt
            self.count.append(prev)
        nb=[[self.var() for _ in range(s)] for _ in range(n)]
        for i in range(n):
            for t in range(s):
                yes=[x[i][u] for u in range(s) if tuple(sorted((t,u))) in es]
                self.add(-nb[i][t],*yes)
                for a in yes:self.add(-a,nb[i][t])
        e={}
        for i,j in it.combinations(range(n),2):
            b=e[i,j]=self.var()
            for t in range(s):
                self.add(-x[i][t],-b,nb[j][t]);self.add(-x[i][t],b,-nb[j][t])
                self.add(-x[j][t],-b,nb[i][t]);self.add(-x[j][t],b,-nb[i][t])
        for a in range(s):
            for b in range(a):self.add(-x[0][a],-x[-1][b])

        rv={};loss=[]
        def rank(i,j,h,side):
            if h<=1:return 1
            if h>min(k,j-i+1):return -1
            key=i,j,h,side
            if key not in rv:rv[key]=self.var()
            return rv[key]
        for j in range(n):
            c=min(j+1,k)
            for side,(u,v) in enumerate(((0,j),(n-1-j,n-1))):
                for h in range(2,c+1):
                    q=rank(u,v,h,side)
                    if c-h>=slack:self.add(q)
                    else:loss.append(-q)
                if j>=k or not j:continue
                q=rank(u,v,j+1,side)
                order=list(range(j+1))
                if side:order=[n-1-i for i in order]
                zz=[order[j-t//2] if t%2==0 else order[t//2] for t in range(j+1)]
                for a,b in zip(zz,zz[1:]):self.add(-q,-e[tuple(sorted((a,b)))])
        for d in range(1,n):
            for i in range(n-d):
                j=i+d;b=e[i,j]
                # With at most two vertices in either incoming interval,
                # |x-y|<=1 automatically.
                fault=self.var() if d>=3 and slack else -1
                if fault!=-1:loss.append(fault);self.add(-fault,-b)
                for h in range(2,min(k+1,d+1)+1):
                    l=rank(i,j,h,0);r=rank(i,j,h,1)
                    xh=rank(i,j-1,h,1);yh=rank(i+1,j,h,0)
                    for out,carry,z,side in [
                        (l,yh,rank(i,j-1,h-1,1),0),
                        (r,xh,rank(i+1,j,h-1,0),1)]:
                        self.add(-carry,out)
                        self.add(-b,-out,carry)
                        self.add(b,-z,out)
                        self.add(b,-out,z,carry)
                        self.add(b,-out,z,fault)
                        self.add(-out,rank(i,j,h-1,side))
                    # An individual red excess cannot exceed total slack.
                    self.add(b,-yh,rank(i,j-1,h-1-slack,1))
                    self.add(b,-xh,rank(i+1,j,h-1-slack,0))
        if loss:
            cnf=CardEnc.atmost(loss,bound=slack,top_id=self.nv,encoding=EncType.seqcounter)
            self.nv=max(self.nv,cnf.nv)
            for c in cnf.clauses:self.sol.add_clause(c)
    def run(self,w,budget):
        assumptions=[]
        for t,col in zip(w,self.count):
            if t:assumptions.append(col[t-1])
            if t<len(col):assumptions.append(-col[t])
        self.sol.conf_budget(budget)
        return self.sol.solve_limited(assumptions=assumptions)
    def word(self):
        model=set(self.sol.get_model())
        return tuple(next(t for t,x in enumerate(row) if x in model) for row in self.x)

# Validate both SAT and UNSAT, including guaranteed positive examples:
# the red distance band has maximum red span k-1, even after extra
# edges are turned blue. This also tests the boundary deficit encoding.
verified=Counter()
for w,k in [((2,2,1,1),3),((2,2,1,1),4)]:
    n=sum(w);words=set(it.permutations([i for i,t in enumerate(w) for _ in range(t)]))
    emin=comb(n,2)-sum(min(i,k-1) for i in range(n))
    pairs=list(it.combinations(range(len(w)),2))
    for bits in range(1<<len(pairs)):
        es=[p for j,p in enumerate(pairs) if bits>>j&1]
        slack=2*(sum(w[i]*w[j] for i,j in es)-emin)
        if slack not in (0,2,4):continue
        expect=any(max(exact(p,es)[:2])<=k for p in words)
        m=Model(n,k,len(w),es,slack)
        res=m.run(w,200000)
        assert res is expect,(w,k,es,slack,res,expect)
        if res:assert max(exact(m.word(),es)[:2])<=k
        m.sol.delete();verified[slack,expect]+=1
for slack in (0,2,4):
    n,k=8,4
    es=[(i,j) for i,j in it.combinations(range(n),2) if j-i>=k]+[(0,1),(1,2)][:slack//2]
    m=Model(n,k,n,es,slack)
    assert m.run((1,)*n,200000) is True and max(exact(m.word(),es)[:2])<=k
    m.sol.delete();verified[slack,True]+=1
print("independent checks (slack, feasibility):",sorted(verified.items()),flush=True)

profiles=[catalogue(es) for es in cores]
for density,stop in [(191,196),(192,252)]:
    jobs=[];models=[]
    for cid,(rows,es) in enumerate(zip(profiles,cores)):
        ws=[w for w in rows if sum(w[i]*w[j] for i,j in es)==density]
        ws.sort(key=lambda w:(-max(w),w))
        m=Model(32,13,len(rows[0]),es,2*(density-190));models.append(m)
        for j,w in enumerate(ws):jobs.append((j,cid,w))
    jobs.sort()
    print("density",density,"profile counts",sorted(Counter(c+1 for _,c,_ in jobs).items()),flush=True)
    excluded=set();hit=False;seen=set()
    for budget in (250,1600,8000,40000,160000):
        statuses=Counter()
        for j,c,w in jobs:
            if time.monotonic()-start>stop or hit:break
            key=c,w
            if key in excluded:continue
            seen.add(key);m=models[c];ok=m.run(w,budget);statuses[ok]+=1
            if ok is False:excluded.add(key)
            if ok is True:
                p=m.word();l,r,blue=exact(p,cores[c])
                assert tuple(p.count(i) for i in range(len(w)))==w
                tri=sum((i,j) in blue and (i,h) in blue and (j,h) in blue
                        for i,j,h in it.combinations(range(32),3))
                mask=sum(1<<j for j,e in enumerate(it.combinations(range(32),2)) if e in blue)
                deg=Counter(v for pair in blue for v in pair)
                mark=next(e for e in sorted(blue) if all(deg[v]==13 for v in e))
                assert max(l,r)<=13 and tri==0 and len(blue)==density
                print("COUNTEREXAMPLE mask",hex(mask),"ranks",l,r,"triangles",tri,"/ 4960",
                      "marked edge",mark,"word",p,flush=True)
                hit=True
        print("budget",budget,"pass",dict(statuses),"distinct excluded",len(excluded),
              "elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>stop or hit or len(excluded)==len(jobs):break
    print("density",density,"exclusions by core",sorted(Counter(c+1 for c,w in excluded).items()),
          "attempted",len(seen),"of",len(jobs),flush=True)
    for m in models:m.sol.delete()
    if hit:break
```
