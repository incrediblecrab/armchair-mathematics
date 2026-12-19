```python
import itertools as it, math, time
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

start=time.monotonic()
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def edge(a,b): return ix[tuple(sorted((a,b)))]
u,v=np.array(E).T
B=(np.arange(4096)[:,None]>>np.arange(12))&1
D=B[:,u]^B[:,v]
S=1-2*B
A=np.array([[edge(f[a],f[b]) for a,b in E] for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
def cycles(path):
    a,b=path[0],path[-1]
    if len(path)>=3 and a in G[b]:
        if path[1]<b: yield tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
        return
    for j in G[b]:
        if j>a and j not in path and all(j not in G[h] for h in path[1:-1]):
            yield from cycles(path+[j])
C=[c for a in G for c in cycles([a])]
def minodd(a,b):
    d=np.full((24,24),999); np.fill_diagonal(d,0)
    for x in (0,12):
        for y,w in ((x,a),(12-x,b)):
            d[u+x,v+y]=w; d[v+x,u+y]=w
    for j in range(24): d=np.minimum(d,d[:,j,None]+d[j,None,:])
    return int(d[np.arange(12),np.arange(12)+12].min())
# Enumerate all skeletons up to core automorphism. Early parity-cover screen:
# a nonunit edge may be given either sign at half-cost 1, but a cycle using it
# must retain original odd length >=9 even when its best cost is <=4.
skeletons=[]; seen=set()
for U0 in it.combinations(range(30),5):
    U=sum(1<<i for i in U0)
    if U in seen: continue
    orbit={sum(1<<int(i) for i in f[list(U0)]) for f in A}
    seen.update(orbit); skeletons.append((U0,len(orbit)))
assert len(seen)==math.comb(30,5)
# Direct enumeration of signed simple-cycle witnesses for at most 5 unit arcs.
wit=defaultdict(set)
def wc(path):
    a,b=path[0],path[-1]
    if len(path)>=5 and a in G[b] and path[1]<b:
        c=tuple(edge(i,j) for i,j in zip(path,path[1:]+path[:1]))
        for r in (1,2):
            if len(c)-r>5: continue
            for ex in it.combinations(c,r):
                unit=tuple(sorted(set(c)-set(ex)))
                for ps in it.product(range(1,4),repeat=r):
                    for par in it.product((0,1),repeat=r):
                        odds=len(unit)+sum(par)
                        cost=sum((8-2*p if f else 2*p) for p,f in zip(ps,par))
                        if odds%2 and cost<=4 and odds+cost>=9:
                            wit[unit].add(tuple(sorted(zip(ex,ps))))
    if len(path)<7:
        for j in G[b]:
            if j>a and j not in path: wc(path+[j])
for a in G: wc([a])
print("exact five-unit skeleton orbits:",len(skeletons),"labeled eligible-length witness assignments by unit count:",
      {j:sum(len(x) for k,x in wit.items() if len(k)==j) for j in (3,4,5)},flush=True)
cases=[]
for U,n in skeletons:
    ws={w for r in (3,4,5) for t in it.combinations(U,r) for w in wit.get(t,()) if not any(i in U for i,p in w)}
    if ws: cases.append((U,n,sorted(ws)))
print("skeletons admitting a witness before extension:",len(cases),sum(n for _,n,_ in cases),
      "witness clauses on these orbit representatives:",sum(len(w) for _,_,w in cases),flush=True)

s=Solver(name="cadical195"); top=1; s.add_clause([1])
def new():
    global top
    top+=1; return top
q=[[new() for _ in range(3)] for e in E]
for a,b,c in q: s.add_clause([-b,a]); s.add_clause([-c,b])
def clause(*ls):
    if 1 not in ls: s.add_clause([z for z in ls if z!=-1])
@lru_cache(None)
def le(ts,r):
    if r<0: return -1
    if r>=3*len(ts): return 1
    if len(ts)==1:
        t=ts[0]
        return -q[t-1][r] if t>0 else q[-1-t][2-r]
    h=new(); m=len(ts)//2; a,b=ts[:m],ts[m:]
    for k in range(max(0,r+1-3*len(b)),min(3*len(a),r+1)+1):
        clause(-h,le(a,k-1),le(b,r-k))
    for k in range(max(0,r-3*len(b)),min(3*len(a),r)+1):
        clause(h,-le(a,k),-le(b,r-k))
    return h
row=[]; lits=[]
for c in C:
    for k in range(1,len(c)+1,2):
        for f0 in it.combinations(c,k):
            f=set(f0); base=2*len(c)-k
            ts=tuple(-(i+1) if i in f else i+1 for i in sorted(c))
            clause(-le(ts,(7-base)//2))
            lits.append([le(ts,(L-base)//2) for L in (9,11,15)])
            row.append([1 if (i+1) in ts else -1 if -(i+1) in ts else 0 for i in range(30)])
R=np.array(row); l9,l11,l15=np.array(lits).T; neg=(R<0).sum(axis=1)
def wide(h,*tails):
    a=set(h)
    for t in tails: a.update(t.tolist())
    a.discard(-1)
    if 1 not in a: s.add_clause(sorted(a))
for i in range(30):
    wide([-q[i][0],q[i][2]],l9[R[:,i]!=0])
for i,j in it.combinations(range(30),2):
    for sg in (-1,1):
        a=abs(R[:,i]+sg*R[:,j])
        wide([-q[i][0],q[i][2],-q[j][0],q[j][2]],l9[a==1],l11[a==2])
for d in D[:2048]:
    h=neg+R@d
    wide([q[i][2] for i in np.flatnonzero(d==0)],l11[h==3],l15[h==5])
def fix(i,p):
    return ([q[i][p-2]] if p>1 else [])+([-q[i][p-1]] if p<4 else [])
@lru_cache(None)
def pattern(w):
    a=new(); ls=[l for i,p in w for l in fix(i,p)]
    for l in ls: s.add_clause([-a,l])
    s.add_clause([a]+[-l for l in ls]); return a
def ints(vals):
    z=[F(float(x)).limit_denominator(10**6) for x in vals]
    den=math.lcm(*(x.denominator for x in z))
    return den,np.array([int(den*x) for x in z],dtype=object)
V=np.r_[D.T,(1-D).T]
def price(p):
    rhs=np.r_[2*p,9-2*p]
    r=linprog(-np.ones(4096),A_ub=V,b_ub=rhs,A_eq=S.T,b_eq=np.ones(12),method="highs")
    assert r.success
    ids=np.flatnonzero(r.x>1e-9); h,x=ints(r.x[ids])
    assert min(x)>=0 and all(S[ids].T@x==h) and all(V[:,ids]@x<=rhs*h)
    g,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(S@y[:12]+V.T@y[12:])>=g
    T=F(int(sum(x)),h)
    assert T==F(int(sum(y[:12])+rhs@y[12:]),g)
    if T<7:
        a=2*y[:12].copy(); w=y[12:]
        for i,(b,c) in enumerate(E):
            for j in (b,c): a[j]+=w[i]+w[30+i]
        a=np.maximum(a,0); weights=2*w
        ends=B[:,u]+B[:,v]; valid=np.all(ends[:,p==4]<2,axis=1)
        W=sum(a)+sum((rhs-1)*weights)
        alpha=max((B@a+((rhs-np.c_[ends,ends])//2)@weights)[valid])
        assert 3*W>7*alpha
        print("WIN",p.tolist(),a.tolist(),weights.tolist(),W,alpha,flush=True)
    return 2*T/(T-1)
stats=Counter(); weighted=Counter(); opt=Counter(); best=F(0); budget=[]
for j,(U,n,ws) in enumerate(cases):
    if time.monotonic()-start>240: break
    gate=new(); s.add_clause([-gate]+[pattern(w) for w in ws])
    ass=[gate]+[q[i][2] if i in U else -q[i][2] for i in range(30)]
    s.conf_budget(1800)
    ans=s.solve_limited(assumptions=ass)
    what="survivor" if ans else "unsat" if ans is False else "budget"
    stats[what]+=1; weighted[what]+=n
    if ans:
        m=set(s.get_model())
        p=np.array([1+sum(x in m for x in z) for z in q])
        assert minodd(2*p,9-2*p)==9 and minodd(2*p,8-2*p)<=4
        chi=price(p); opt[str(chi)]+=1
        if chi>best:
            best=chi
            print("record",j,U,"".join(map(str,p)),str(chi),flush=True)
    if ans is None: budget.append(U)
    s.add_clause([-gate])
print("exact five-unit scan",dict(stats),"labeled skeleton counts",dict(weighted),
      "one unrestricted optimum per SAT skeleton",dict(opt),"budget examples",budget[:5],
      "seconds",round(time.monotonic()-start,2),flush=True)
```
