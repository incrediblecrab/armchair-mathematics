```python
import itertools as it, math, time, hashlib
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog
from fractions import Fraction

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ix[min(u,v),max(u,v)]

aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
images = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
pair = [(1<<u)|(1<<v) for u,v in E]
allowed = [sum(1<<m for m in range(4096) if m&b!=b) for b in pair]
def maskcount(s):
    z = (1<<4096)-1
    while s:
        b = s&-s
        z &= allowed[b.bit_length()-1]
        s ^= b
    return z.bit_count()

# P6 + 3 K2 is not the only possibility: C4 + 4 K2 also has
# 567 independent masks (7*3**4). Include chorded core 4-cycles.
def match(vs):
    if not vs:
        yield 0
        return
    u = min(vs)
    for v in G[u]:
        if v in vs:
            for z in match(vs-{u,v}):
                yield z | (1<<edge(u,v))
def generate(P,s,sz,cyc):
    if len(P)==sz:
        if cyc:
            if min(P)!=P[0] or P[1]>P[-1] or not G.has_edge(P[-1],P[0]):
                return
            s |= 1<<edge(P[-1],P[0])
        elif P[0]>P[-1]:
            return
        for z in match(set(G)-set(P)):
            yield s|z
        return
    for v in G[P[-1]]:
        if v not in P:
            yield from generate(P+[v],s | (1<<edge(P[-1],v)),sz,cyc)

seen, reps = set(),{}
for sz,cyc in [(6,False),(4,True)]:
    old = len(reps)
    for u in G:
        for s in generate([u],0,sz,cyc):
            if s in seen:
                continue
            orbit = set(map(int,np.bitwise_or.reduce(
                images[[i for i in range(30) if s>>i&1]],axis=0)))
            seen.update(orbit)
            assert maskcount(s)==567
            reps[min(orbit)] = len(orbit)
    print("shape",("cycle" if cyc else "path"),sz,"+ matching:",
          len(reps)-old,"orbits",flush=True)
print("generated",len(reps),"of 85 minimum-mask orbits",flush=True)

cycles = []
def visit(P):
    u = P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cycles.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    if len(P)<7:
        for v in G[u]:
            if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]):
                visit(P+[v])
for u in G:
    visit([u])
signed = [(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(C)),
           9*((f.bit_count()-1)//2))
          for C in cycles for f in range(1,1<<len(C)) if f.bit_count()%2]

def specialize(s):
    U = [e for e in range(30) if not s>>e&1]
    D = {e:(1,2,3) for e in U}
    cuts = {}
    for terms,b in signed:
        r = tuple(sorted((e,a) for e,a in terms if e in D))
        b -= 4*sum(a for e,a in terms if e not in D)
        if sum(3 if a==1 else -1 for e,a in r)>b:
            cuts[r] = min(cuts.get(r,b),b)
    while True:
        old = D.copy()
        for r,b in cuts.items():
            low = sum(min(a*p for p in D[e]) for e,a in r)
            if low>b:
                return None
            for e,a in r:
                base = low-min(a*p for p in D[e])
                D[e] = tuple(p for p in D[e] if base+a*p<=b)
        if D==old:
            break
    cuts = {r:b for r,b in cuts.items() if sum(max(a*p for p in D[e]) for e,a in r)>b}
    return U,D,cuts

def count_profiles(U,D,cuts):
    def bc(J,K,x):
        return x.reshape(tuple(len(D[j]) if j in K else 1 for j in J))
    fac = {(e,):np.ones(len(D[e]),np.int64) for e in U}
    for r,b in cuts.items():
        J = tuple(e for e,a in r)
        good = sum(a*bc(J,(e,),np.array(D[e],np.int8)) for e,a in r)<=b
        fac[J] = fac.get(J,1)*good
    left = set(U)
    while left:
        def scope(e):
            return tuple(sorted(set().union(*(K for K in fac if e in K))))
        e = min(left,key=lambda j:(math.prod(len(D[i]) for i in scope(j)),j))
        J = scope(e)
        acc = np.ones(tuple(len(D[j]) for j in J),np.int64)
        for K in list(fac):
            if e in K:
                acc *= bc(J,K,fac.pop(K))
        K = tuple(i for i in J if i!=e)
        fac[K] = fac.get(K,1)*acc.sum(axis=J.index(e))
        left.remove(e)
    return int(fac[()])

def fractional(s,U,p):
    ms = [m for m in range(4096) if all(m&b!=b for e,b in enumerate(pair) if s>>e&1)]
    V = np.array([[(m>>v)&1 for m in ms] for v in range(12)])
    B = np.array([[int(m&pair[e]==pair[e]) for m in ms] for e in U])
    pu = np.array([p[e] for e in U])
    lp = linprog(np.zeros(len(ms)),A_eq=np.vstack((np.ones(len(ms)),V)),
                 b_eq=[7]+[3]*12,A_ub=np.vstack((B,-B)),
                 b_ub=np.r_[4-pu,pu-3],method="highs-ds")
    if not lp.success:
        return None
    mass = [(ms[i],Fraction(float(lp.x[i])).limit_denominator(10**7))
            for i in np.flatnonzero(lp.x>1e-10)]
    assert sum(x for m,x in mass)==7
    assert all(sum(x for m,x in mass if m>>v&1)==3 for v in range(12))
    return [sum(x for m,x in mass if m&b==b) for b in pair]

def certify(s,U,D,cuts):
    with Solver(name="g4") as outer, Solver(name="g4") as inner:
        lo = lambda e:2*e+1
        hi = lambda e:2*e+2
        for e in U:
            outer.add_clause([-lo(e),-hi(e)])
            if 1 not in D[e]: outer.add_clause([-lo(e)])
            if 2 not in D[e]: outer.add_clause([lo(e),hi(e)])
            if 3 not in D[e]: outer.add_clause([-hi(e)])
        for r,b in cuts.items():
            for vals in it.product(*(D[e] for e,a in r)):
                if sum(a*p for (e,a),p in zip(r,vals))!=b+1:
                    continue
                cl = []
                for (e,a),p in zip(r,vals):
                    if a==1 and p>min(D[e]):
                        cl.append(lo(e) if p==2 else -hi(e))
                    if a==-1 and p<max(D[e]):
                        cl.append(hi(e) if p==2 else -lo(e))
                outer.add_clause(cl)
        nv = it.count(1)
        X = [[next(nv) for _ in range(7)] for _ in range(12)]
        def le(xs,k,g=0):
            for sub in it.combinations(xs,k+1):
                inner.add_clause(([-g] if g else [])+[-i for i in sub])
        for xs in X:
            le(xs,3); le([-i for i in xs],4)
        u,v = E[(s&-s).bit_length()-1]
        for j in range(7):
            inner.add_clause([X[u][j] if j<3 else -X[u][j]])
            inner.add_clause([X[v][j] if 3<=j<6 else -X[v][j]])
        guard = {}
        for e,(u,v) in enumerate(E):
            if e not in D:
                for x,y in zip(X[u],X[v]):
                    inner.add_clause([-x,-y])
            else:
                ov = []
                for x,y in zip(X[u],X[v]):
                    z = next(nv); ov.append(z)
                    for cl in ([-z,x],[-z,y],[-x,-y,z]):
                        inner.add_clause(cl)
                for h in (1,2):
                    g = guard[e,"L",h] = next(nv)
                    le([-z for z in ov],7-h,g)
                    g = guard[e,"H",h] = next(nv)
                    le(ov,h,g)
        nc = nf = 0
        while outer.solve():
            if nc%128==0 and time.monotonic()-start>246:
                return "timeout",nc,nf
            M = set(outer.get_model())
            p = [4 if e not in D else 1 if lo(e) in M else 3 if hi(e) in M else 2
                 for e in range(30)]
            assert all(p[e] in D[e] for e in U)
            assert all(sum(a*p[e] for e,a in r)<=b for r,b in cuts.items())
            req, pref = [],[]
            for e in U:
                j = p[e]
                if j<3: req.append(guard[e,"L",3-j])
                if j>1: req.append(guard[e,"H",4-j])
                if j==1: pref.append(guard[e,"H",2])
                if j==3: pref.append(guard[e,"L",1])
            inner.conf_budget(180)
            ok = inner.solve_limited(assumptions=req+pref)
            if ok or inner.solve(assumptions=req):
                M = set(inner.get_model())
                Xv = [sum(1<<j for j,x in enumerate(xs) if x in M) for xs in X]
                assert all(x.bit_count()==3 for x in Xv)
                rs = [(Xv[u]&Xv[v]).bit_count() for u,v in E]
            else:
                rs = fractional(s,U,p)
                print("unscaled UNSAT",s,"".join(map(str,p)),"fractional feasible",
                      rs is not None,flush=True)
                if rs is None:
                    return "check separator",nc,nf
                nf += 1
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            cl = []
            for e in U:
                js = [j for j in (1,2,3) if 3-j<=rs[e]<=4-j]
                if min(js)==2: cl.append(lo(e))
                if min(js)==3: cl.append(-hi(e))
                if max(js)==2: cl.append(hi(e))
                if max(js)==1: cl.append(-lo(e))
            outer.add_clause(cl)
            nc += 1
        return "all",nc,nf

jobs, empty = [],[]
for s,orb in reps.items():
    data = specialize(s)
    if data is None:
        empty.append((s,orb))
    else:
        U,D,cuts = data
        jobs.append((math.prod(map(len,D.values())),s,orb,data))
done = []
for _,s,orb,(U,D,cuts) in sorted(jobs):
    N = count_profiles(U,D,cuts)
    if s==3215660:
        assert N==1080861
    status,nc,nf = certify(s,U,D,cuts)
    if status!="all":
        print("stopped at",s,status,"certificates",nc,flush=True)
        break
    done.append((s,orb,N,nc,nf))
    if len(done)<=3 or len(done)%10==0:
        print("solved",len(done),"latest (S,orbit size,profiles,certificates,fractional-only)",
              done[-1],"seconds",round(time.monotonic()-start,2),flush=True)
print("exact zero-optimum nonempty orbits",sum(n>0 for s,o,n,c,f in done),
      "empty via propagation",empty,
      "labeled skeletons",sum(o for s,o,n,c,f in done),
      "profiles over reps",sum(n for s,o,n,c,f in done),
      "fully labeled profiles",sum(o*n for s,o,n,c,f in done),
      "verified certificates",sum(c for s,o,n,c,f in done),
      "fractional-only",sum(f for s,o,n,c,f in done))
if done:
    print("min/max eligible profiles",min(r[2] for r in done),max(r[2] for r in done),
          "census digest",hashlib.sha256(repr(sorted(done)).encode()).hexdigest())
if len(done)<len(jobs):
    print("completed representatives",[r[0] for r in done])
```
