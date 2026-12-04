```python
import itertools as it
import math
import random
import time
from collections import Counter
from fractions import Fraction
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

# Generate exposed vertices of the GLOBAL eligible integer hull. A
# lexicographic objective has a unique optimum and is a single linear
# objective (base 5). Choose its signs/order randomly, but never constrain
# the unit count during optimization. Retain the requested strata afterward.
G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
def ei(a,b): return ix[tuple(sorted((a,b)))]
aut=np.array([tuple(ei(f[u],f[v]) for u,v in E)
              for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()])
def canon(p): return min(bytes(row) for row in np.asarray(p,dtype=np.uint8)[aut])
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
        a=(0,)+sep+(t,); ls=[b-c for b,c in zip(a[1:],a)]
        if max(ls)<=8: out.add(tuple((9-x)//2 if x%2 else x//2 for x in ls))
    return out
bad={n:set().union(*(patterns(n,t) for t in (3,5,7) if t>=n)) for n in set(map(len,C))}
tight={n:patterns(n,9)-bad[n] for n in bad}
def eligible(p):
    return min(p)>=1 and max(p)<=4 and all(tuple(p[i] for i in c) not in bad[len(c)] for c in C)
def var(i,x): return 4*i+x
def make(tightness):
    s=Solver(name="g4"); z=120; why=[[] for _ in E]
    for i in range(30):
        vs=[var(i,x) for x in range(1,5)]; s.add_clause(vs)
        for a,b in it.combinations(vs,2): s.add_clause([-a,-b])
    for c in C:
        for q in sorted(bad[len(c)]): s.add_clause([-var(i,x) for i,x in zip(c,q)])
        if tightness:
            for q in sorted(tight[len(c)]):
                mid=[i for i,x in zip(c,q) if x in (2,3)]
                if not mid: continue
                z+=1
                for i,x in zip(c,q): s.add_clause([-z,var(i,x)])
                for i in mid: why[i].append(z)
    if tightness:
        for i in range(30): s.add_clause([var(i,1),var(i,4)]+why[i])
    return s
def lex(s,priority,high):
    prefix=[]; p=[0]*30
    for i in priority:
        for x in ((4,3,2,1) if high[i] else (1,2,3,4)):
            lit=var(i,x)
            if s.solve(assumptions=prefix+[lit]):
                prefix.append(lit); p[i]=x; break
        else: raise AssertionError("infeasible prefix")
    return tuple(p)
def check_moves(p):
    mid=[i for i,x in enumerate(p) if x in (2,3)]
    def test(move):
        q=list(p); r=list(p)
        for i,d in move: q[i]+=d; r[i]-=d
        return eligible(q) and eligible(r)
    assert not any(test(((i,1),)) for i in mid)
    assert not any(test(((i,1),(j,d))) for i,j in it.combinations(mid,2) for d in (-1,1))

# Compute the actual fractional optimum, with exact primal and dual
# equalities and exact pricing of all 4096 terminal masks. With palette
# surplus normalized to 1, every terminal has mass (T-1)/2.
K=4096
bits=(np.arange(K)[None,:]>>np.arange(12)[:,None])&1
S=(1-2*bits).astype(np.int64)
B=np.array([row for u,v in E for row in (bits[u]^bits[v],1-(bits[u]^bits[v]))],dtype=np.int64)
A=np.vstack((S,B))
Sf=S.astype(float); Bf=B.astype(float)
def ints(xx):
    fs=[Fraction(float(x)).limit_denominator(1000000) for x in xx]
    d=math.lcm(*(x.denominator for x in fs))
    vals=[int(x*d) for x in fs]
    assert 400000*max(map(abs,vals),default=0)<2**62 and d<2**62
    return d,np.array(vals,dtype=np.int64)
def exact(p):
    L=np.array([y for x in p for y in (2*x,9-2*x)],dtype=np.int64)
    r=linprog(-np.ones(K),A_eq=Sf,b_eq=np.ones(12),A_ub=Bf,b_ub=L,
              bounds=(0,None),method="highs-ds")
    assert r.success,r.message
    js=np.flatnonzero(r.x>1e-10)
    d,v=ints(r.x[js]); assert min(v)>0
    assert np.all(S[:,js]@v==d) and np.all(B[:,js]@v<=L*d)
    T=Fraction(int(v.sum()),d)
    e,y=ints(-np.r_[r.eqlin.marginals,r.ineqlin.marginals])
    assert min(y[12:])>=0 and min(y@A)>=e
    assert Fraction(int(y[:12].sum()+y[12:]@L),e)==T
    return T,(d,list(zip(map(int,js),map(int,v)))),(e,y.tolist())

rng=random.Random(631979)
st=time.monotonic(); ref=tuple(map(int,"123421144244123221424442324443"))
T0,_,dual0=exact(ref)
print("reference units, exact T, chi_f",ref.count(4),T0,2*T0/(T0-1),flush=True)
rng.shuffle(tmp:=list(range(30)))
s=make(True); independent=make(False)
seeds=[(ref,dual0)]
hist={n:Counter() for n in range(3,9)}
seen=set(); best=None; bestinfo=None; generated=Counter(); counts=Counter()
for trial in range(2400):
    if time.monotonic()-st>230: break
    priority=list(range(30)); rng.shuffle(priority)
    if trial%4==0:
        pr=rng.uniform(.14,.55); high=[rng.random()<pr for i in E]
    else:
        seed,(_,y)=rng.choice(seeds)
        # Descend the previous exact dual, and randomize its flat directions.
        # The zero-cost chords in a dual often permit a different worst face.
        grad=[y[12+2*i]-y[13+2*i] for i in range(30)]
        high=[(a<0 if a else (seed[i]==4 or (seed[i]!=1 and rng.random()<.30)))
              for i,a in enumerate(grad)]
        for i in rng.sample(range(30),rng.randrange(2,10)): high[i]=not high[i]
        jitter={i:rng.random() for i in priority}
        priority.sort(key=lambda i:-(abs(grad[i])/max(1,max(map(abs,grad)))+jitter[i]*1.3))
    p=lex(s,priority,high)
    assert eligible(p)
    if trial<5 or trial%61==0:
        assert lex(independent,priority,high)==p
        counts["independent_global_vertex_rechecks"]+=1
    nu=p.count(4); generated[nu]+=1
    if nu not in hist: continue
    key=canon(p)
    if key in seen: continue
    seen.add(key); check_moves(p); counts["two_edge_tests_passed"]+=1
    T,primal,dual=exact(p)
    hist[nu][T]+=1
    if T<9 and len(seeds)<180 and (T<=8 or rng.random()<.2):
        seeds.append((p,dual))
    if best is None or T<best:
        best=T; bestinfo=(p,priority.copy(),high.copy(),primal,dual)
        print("new in-stratum record trial",trial,"units",nu,"T",T,"chi",2*T/(T-1),
              "profile",''.join(map(str,p)),"elapsed",round(time.monotonic()-st,1),flush=True)
    if T<7: break
    if len(seen)%200==0:
        print("exactly priced",len(seen),"generated",sum(generated.values()),"elapsed",round(time.monotonic()-st,1),flush=True)
s.delete(); independent.delete()
print("generated by unit count",dict(sorted(generated.items())),"checks",dict(counts))
print("exact distinct orbit histogram (T:count)",{n:{str(t):k for t,k in sorted(h.items())} for n,h in hist.items()})
if bestinfo:
    p,order,high,primal,dual=bestinfo
    print("best profile",''.join(map(str,p)),"signed 1-based priority (positive=maximize)",
          [(i+1)*(1 if high[i] else -1) for i in order])
    print("exact primal (denominator, mask:numerator)",primal)
    print("exact dual denominator",dual[0],"nonzero (0..11 terminal, 12..71 path)",[(i,x) for i,x in enumerate(dual[1]) if x])
print("elapsed",round(time.monotonic()-st,1),flush=True)
```
