```python
import itertools as it, math, time
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ix[min(u,v),max(u,v)]

# Verify the overlap test directly from disjoint 3-subsets of [7].
T = [x for x in range(128) if x.bit_count()==3]
A = np.array([[not(x&y) for y in T] for x in T])
walk = [np.eye(len(T),dtype=bool)]
for j in range(8):
    walk.append(walk[-1] @ A)
for j in range(1,5):
    exact = walk[2*j] & walk[9-2*j]
    assert np.array_equal(exact,np.array([[3-j <= (x&y).bit_count() <= 4-j
                                           for y in T] for x in T]))

# Census by independent-mask count, distinguishing actual degree >=3
# from disconnected unions of paths and cycles.
autos = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
images = np.array([[1<<edge(f[u],f[v]) for f in autos] for u,v in E],np.uint32)
lut = np.zeros((3,1024,120),np.uint32)
for j in range(3):
    for x in range(1,1024):
        b = x&-x
        lut[j,x] = lut[j,x^b] | images[10*j+b.bit_length()-1]
def canon(xs):
    ans = np.empty_like(xs)
    for i in range(0,len(xs),1024):
        x = xs[i:i+1024]
        ans[i:i+len(x)] = (lut[0,x&1023] | lut[1,(x>>10)&1023] |
                             lut[2,x>>20]).min(axis=1)
    return np.unique(ans)

full = (1<<4096)-1
pair = [(1<<u)|(1<<v) for u,v in E]
ind = [sum(1<<m for m in range(4096) if m&b!=b) for b in pair]
cross = [sum(1<<m for m in range(4096) if (m&b).bit_count()==1) for b in pair]
bits = np.array([1<<e for e in range(30)],np.uint32)
reps = np.array([0],np.uint32)
groups = defaultdict(list)
for k in range(1,9):
    more = reps[:,None] | bits
    keep = []
    for z in canon(np.unique(more[more!=reps[:,None]])):
        s = int(z)
        I = C = full
        once = twice = thrice = 0
        parts = []
        while z:
            x = int(z); b = x&-x; e = b.bit_length()-1
            z = x^b
            I &= ind[e]; C &= cross[e]
            q = pair[e]
            thrice |= twice&q; twice |= once&q; once |= q
            J = [p for p in parts if p&q]
            parts = [p for p in parts if not p&q]+[q|sum(J)]
        if not C:
            continue
        keep.append(s)
        if k>=5 and (thrice or len(parts)>1):
            tag = "branching" if thrice else "disconnected-unbranched"
            groups[k,tag].append((I.bit_count(),s))
    reps = np.array(keep,np.uint32)

jobs = []
for key,rows in sorted(groups.items()):
    m = min(n for n,s in rows)
    S = sorted(s for n,s in rows if n==m)
    print("minimum",key,"masks",m,"orbits",len(S),"total orbits",len(rows),flush=True)
    if m!=567:  # This entire stratum was already certified.
        jobs.append((m,key,S))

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
           9*((f.bit_count()-1)//2)) for C in cycles
          for f in range(1,1<<len(C)) if f.bit_count()%2]

def specialize(s):
    D = {e:(1,2,3) for e in range(30) if not s>>e&1}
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
                return None,None
            for e,a in r:
                base = low-min(a*p for p in D[e])
                D[e] = tuple(p for p in D[e] if base+a*p<=b)
        if D==old:
            break
    cuts = {r:b for r,b in cuts.items() if sum(max(a*p for p in D[e]) for e,a in r)>b}
    return D,cuts

def count(D,cuts):
    def bc(J,K,x):
        return x.reshape(tuple(len(D[j]) if j in K else 1 for j in J))
    fac = {(e,):np.ones(len(D[e]),np.int64) for e in D}
    for r,b in cuts.items():
        J = tuple(e for e,a in r)
        good = sum(a*bc(J,(e,),np.array(D[e],np.int8)) for e,a in r)<=b
        fac[J] = fac.get(J,1)*good
    left = set(D)
    while left:
        def scope(e):
            return tuple(sorted(set().union(*(K for K in fac if e in K))))
        e = min(left,key=lambda j:(math.prod(len(D[i]) for i in scope(j)),j))
        J = scope(e)
        acc = np.ones(tuple(len(D[j]) for j in J),np.int64)
        for K in list(fac):
            if e in K: acc *= bc(J,K,fac.pop(K))
        K = tuple(i for i in J if i!=e)
        fac[K] = fac.get(K,1)*acc.sum(axis=J.index(e))
        left.remove(e)
    return int(fac[()])

example = False
def certify(s,D,cuts,want_example):
    global example
    lo = lambda e:2*e+1
    hi = lambda e:2*e+2
    with Solver(name="g4") as outer, Solver(name="g4") as inner:
        for e in D:
            outer.add_clause([-lo(e),-hi(e)])
            if 1 not in D[e]: outer.add_clause([-lo(e)])
            if 2 not in D[e]: outer.add_clause([lo(e),hi(e)])
            if 3 not in D[e]: outer.add_clause([-hi(e)])
        for r,b in cuts.items():
            for vals in it.product(*(D[e] for e,a in r)):
                if sum(a*p for (e,a),p in zip(r,vals))!=b+1: continue
                cl = []
                for (e,a),p in zip(r,vals):
                    if a==1 and p>min(D[e]): cl.append(lo(e) if p==2 else -hi(e))
                    if a==-1 and p<max(D[e]): cl.append(hi(e) if p==2 else -lo(e))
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
                for x,y in zip(X[u],X[v]): inner.add_clause([-x,-y])
            else:
                ov = []
                for x,y in zip(X[u],X[v]):
                    z = next(nv); ov.append(z)
                    for cl in ([-z,x],[-z,y],[-x,-y,z]): inner.add_clause(cl)
                for h in (1,2):
                    g = guard[e,"L",h] = next(nv); le([-z for z in ov],7-h,g)
                    g = guard[e,"H",h] = next(nv); le(ov,h,g)
        nc = 0
        while outer.solve():
            if nc%256==0 and time.monotonic()-start>252:
                return None
            M = set(outer.get_model())
            p = [4 if e not in D else 1 if lo(e) in M else 3 if hi(e) in M else 2
                 for e in range(30)]
            assert all(p[e] in D[e] for e in D)
            assert all(sum(a*p[e] for e,a in r)<=b for r,b in cuts.items())
            req,pref = [],[]
            for e in D:
                j = p[e]
                if j<3: req.append(guard[e,"L",3-j])
                if j>1: req.append(guard[e,"H",4-j])
                if j==1: pref.append(guard[e,"H",2])
                if j==3: pref.append(guard[e,"L",1])
            inner.conf_budget(180)
            if not inner.solve_limited(assumptions=req+pref) and not inner.solve(assumptions=req):
                print("PRICE AT FRACTIONAL TARGET NEXT",s,"".join(map(str,p)),flush=True)
                return None
            M = set(inner.get_model())
            colors = [sum(1<<j for j,x in enumerate(xs) if x in M) for xs in X]
            assert all(x.bit_count()==3 for x in colors)
            rs = [(colors[u]&colors[v]).bit_count() for u,v in E]
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            if want_example and not example:
                print("branching certificate S, profile, terminal 7-bit color sets:",
                      s,"".join(map(str,p)),colors,flush=True)
                example = True
            cl = []
            for e in D:
                if rs[e]==0: cl.append(-hi(e))
                if rs[e]==1: cl.append(lo(e))
                if rs[e]==2: cl.append(hi(e))
                if rs[e]==3: cl.append(-lo(e))
            outer.add_clause(cl)
            nc += 1
        return nc

stop = False
for m,key,ss in sorted(jobs):
    nrep = nlab = profiles = labeled = boxes = empty = 0
    for s in ss:
        if time.monotonic()-start>252:
            stop = True
            break
        D,cuts = specialize(s)
        n = count(D,cuts) if D is not None else 0
        c = certify(s,D,cuts,key[1]=="branching") if n else 0
        if c is None:
            stop = True
            break
        z = np.bitwise_or.reduce(images[[i for i in range(30) if s>>i&1]],axis=0)
        orb = len(np.unique(z))
        nrep += 1; nlab += orb; profiles += n; labeled += orb*n; boxes += c; empty += not n
    print("exact stratum",key,"masks",m,"done",nrep,"of",len(ss),
          "empty",empty,"labeled skeletons",nlab,"profiles on reps",profiles,
          "labeled profiles",labeled,"color boxes",boxes,
          "seconds",round(time.monotonic()-start,1),flush=True)
    if stop: break
```
