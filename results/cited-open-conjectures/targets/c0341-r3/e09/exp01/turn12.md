```python
import itertools as it
import math
import random
import time
from collections import Counter
from fractions import Fraction as Q
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import ITotalizer
from scipy.optimize import linprog

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
aut=np.array([tuple(ei(f[u],f[v]) for u,v in E)
              for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
def canon(p): return min(row.tobytes() for row in np.asarray(p,dtype=np.uint8)[aut])
def induced(s,path):
    for v in G[path[-1]]:
        if v<=s or v in path or any(v in G[w] for w in path[1:-1]): continue
        q=path+[v]
        if len(q)>=3 and v in G[s]:
            if q[1]<v: yield tuple(ei(a,b) for a,b in zip(q,q[1:]+q[:1]))
        else: yield from induced(s,q)
C=sorted(c for s in range(12) for c in induced(s,[s]))
def patterns(n,t):
    out=set()
    for sep in it.combinations(range(1,t),n-1):
        a=(0,)+sep+(t,); ls=[y-x for x,y in zip(a,a[1:])]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
tight={n:patterns(n,9)-bad[n] for n in bad}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in bad[len(c)] for c in C)
def checkvertex(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    covered={i for c in C if tuple(p[i] for i in c) in tight[len(c)] for i in c}
    assert covered.issuperset(mid)
    for i,j in it.combinations(mid,2):
        for d in (-1,1):
            q=list(p); q[i]+=1; q[j]+=d
            if eligible(q):
                q[i]-=2; q[j]-=2*d
                assert not eligible(q)

bits=(np.arange(4096)[None,:]>>np.arange(12)[:,None])&1
S=(1-2*bits).astype(np.int64)
B=np.array([row for u,v in E for row in (bits[u]^bits[v],1-(bits[u]^bits[v]))],dtype=np.int64)
A=np.vstack((S,B)); Sf=S.astype(float); Bf=B.astype(float)
def ints(xx):
    fs=[Q(float(x)).limit_denominator(1000000) for x in xx]
    d=math.lcm(*(x.denominator for x in fs)); v=[int(x*d) for x in fs]
    assert 400000*max([d]+list(map(abs,v)))<2**62
    return d,np.array(v,dtype=np.int64)
def exact(p):
    L=np.array([y for x in p for y in (2*x,9-2*x)],dtype=np.int64)
    r=linprog(-np.ones(4096),A_eq=Sf,b_eq=np.ones(12),A_ub=Bf,b_ub=L,
              bounds=(0,None),method="highs-ds")
    assert r.success,r.message
    js=np.flatnonzero(r.x>1e-10); d,v=ints(r.x[js])
    assert min(v)>0 and np.all(S[:,js]@v==d) and np.all(B[:,js]@v<=L*d)
    T=Q(int(v.sum()),d)
    e,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(y@A)>=e and Q(int(y[:12].sum()+y[12:]@L),e)==T
    return T,(d,list(zip(map(int,js),map(int,v)))),(e,tuple(map(int,y)))

# Convert each exact dual into a global integer linear objective in p.
# Restrict only to a BOX FACE (some 1s and 4s prescribed); optimizing a
# linear functional there and breaking ties lexicographically exposes a
# genuine vertex of the unrestricted eligible integer hull. There is NO
# unit-count constraint, not even during tie-breaking.
def var(i,x): return 4*i+x
def ge(i,t): return 121+3*i+t-2
base=[]; z=210; why=[[] for i in E]
for i in range(30):
    vs=[var(i,x) for x in range(1,5)]; base.append(vs)
    for a,b in it.combinations(vs,2): base.append([-a,-b])
    for x in range(1,5):
        for t in (2,3,4): base.append([-var(i,x),ge(i,t) if x>=t else -ge(i,t)])
for c in C:
    for q in sorted(bad[len(c)]): base.append([-var(i,x) for i,x in zip(c,q)])
    for q in sorted(tight[len(c)]):
        mid=[i for i,x in zip(c,q) if x in (2,3)]
        if not mid: continue
        z+=1
        for i,x in zip(c,q): base.append([-z,var(i,x)])
        for i in mid: why[i].append(z)
for i in range(30): base.append([var(i,1),var(i,4)]+why[i])
rng=random.Random(741827)
def optimize(p,y):
    grad=[y[12+2*i]-y[13+2*i] for i in range(30)]
    div=math.gcd(*grad)
    if div: grad=[x//div for x in grad]
    # Pins with extremal labels are supporting hyperplanes, irrespective
    # of whether the source of the dual was itself a hull vertex.
    ones=[i for i,x in enumerate(p) if x==1]
    units=[i for i,x in enumerate(p) if x==4]
    rng.shuffle(ones); rng.shuffle(units)
    fixed=ones[:rng.randrange(len(ones)+1)]+units[:rng.randrange(min(6,len(units))+1)]
    prefix=[var(i,p[i]) for i in fixed]
    order=[i for i in range(30) if i not in fixed]; rng.shuffle(order)
    prob=rng.uniform(.09,.47)
    high={i:(rng.random()<prob) for i in order}
    penalties=[(ge(i,t) if g>0 else -ge(i,t)) for i,g in enumerate(grad)
               if i not in fixed for t in (2,3,4) for _ in range(abs(g))]
    def cost(q):
        return sum(abs(grad[i])*((q[i]-1) if grad[i]>0 else (4-q[i])) for i in order)
    if len(penalties)>290: return None
    with Solver(name="g4",bootstrap_with=base) as s:
        if penalties:
            hi=cost(p); lo=0
            with ITotalizer(lits=penalties,ubound=min(hi,len(penalties)-1),top_id=z) as tot:
                for cl in tot.cnf.clauses: s.add_clause(cl)
                while lo<hi:
                    m=(lo+hi)//2
                    if s.solve(assumptions=prefix+[-tot.rhs[m]]): hi=m
                    else: lo=m+1
                if lo<len(penalties): prefix.append(-tot.rhs[lo])
        else: lo=0
        q=list(p)
        for i in order:
            for x in ((4,3,2,1) if high[i] else (1,2,3,4)):
                lit=var(i,x)
                if s.solve(assumptions=prefix+[lit]):
                    prefix.append(lit); q[i]=x; break
            else: raise AssertionError("no lexicographic extension")
        assert cost(q)==lo and eligible(q)
        return tuple(q)

flagged=[
"333114314141113111423424434121","341233222144114212324421434312",
"343314221133332411323443414134","341314211144323422442332141133",
"341331233242413214424114214213","341331241442241244312222333423",
"323134142213413231423423413144","314344433111321414211241411331"]
prior=["332111344344331323434123411142","123421144244123221424442324443"]
t0=time.monotonic(); pool=[]; seen=set(); best=None; bestinfo=None
for text in flagged+prior:
    p=tuple(map(int,text)); assert eligible(p)
    T,pr,du=exact(p); pool.append((p,T,du[1]))
    if text in flagged:
        print("slice failure",text,"units",p.count(4),"exact T",T,"chi_f",2*T/(T-1),flush=True)
    if 3<=p.count(4)<=8 and (best is None or T<best):
        best=T; bestinfo=(text,pr,du)
stat=Counter(); hist={n:Counter() for n in range(3,9)}
for trial in range(5000):
    if time.monotonic()-t0>235 or best<7: break
    if trial%4==0: p,T,y=rng.choice(pool[:10])
    else:
        batch=rng.sample(pool,min(len(pool),rng.choice((1,3,7))))
        p,T,y=min(batch,key=lambda v:v[1])
    q=optimize(p,y)
    if q is None: stat["large_objective_skipped"]+=1; continue
    nu=q.count(4)
    if nu not in hist: stat["outside_stratum"]+=1; continue
    k=canon(q)
    if k in seen: stat["repeated_orbit"]+=1; continue
    seen.add(k); checkvertex(q)
    T2,pr,du=exact(q); hist[nu][T2]+=1
    assert T2<=T
    if T2<T: stat["strict_dual_descent"]+=1
    if len(pool)<400 or rng.random()<.03:
        pool.append((q,T2,du[1]))
    if T2<best:
        best=T2; bestinfo=(''.join(map(str,q)),pr,du)
        print("improved",trial,"units",nu,"T",best,"chi_f",2*best/(best-1),
              "profile",bestinfo[0],flush=True)
    if len(seen)%250==0: print("vertices",len(seen),"elapsed",round(time.monotonic()-t0,1),flush=True)
print("new-run exposed orbits",len(seen),"stats",dict(stat),
      "exact T histogram",{n:{str(t):c for t,c in sorted(h.items())} for n,h in hist.items()})
print("best",bestinfo[0],"T",best,"chi_f",2*best/(best-1),"primal",bestinfo[1])
e,y=bestinfo[2]
print("dual denominator",e,"nonzero entries",[(i,a) for i,a in enumerate(y) if a],
      "elapsed",round(time.monotonic()-t0,1),flush=True)
```
