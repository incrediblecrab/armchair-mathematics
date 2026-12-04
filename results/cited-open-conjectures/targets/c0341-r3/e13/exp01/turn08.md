```python
import itertools as it, math, time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ix[min(u,v),max(u,v)]

aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
im = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
pair = [(1<<u)|(1<<v) for u,v in E]
ind = [sum(1<<m for m in range(4096) if m&b!=b) for b in pair]
reps = {}
seen = set()
for u in G:
    for H in it.combinations([edge(u,v) for v in G[u]],3):
        for J in it.combinations(set(range(30))-set(H),2):
            es = H+J
            s = sum(1<<e for e in es)
            if s in seen: continue
            orbit = set(map(int,np.bitwise_or.reduce(im[list(es)],axis=0)))
            seen.update(orbit)
            masks = (1<<4096)-1
            for e in es: masks &= ind[e]
            if masks.bit_count()==1296:
                B = nx.Graph([E[e] for e in es])
                if nx.is_bipartite(B): reps[min(orbit)] = len(orbit)
assert len(reps)==61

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
for u in G: visit([u])
signed = [(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(C)),
           9*((f.bit_count()-1)//2)) for C in cycles
          for f in range(1,1<<len(C)) if f.bit_count()%2]

def data(s):
    D = {e:(1,2,3) for e in range(30) if not s>>e&1}
    R = {}
    for terms,b in signed:
        r = tuple(sorted((e,a) for e,a in terms if e in D))
        b -= 4*sum(a for e,a in terms if e not in D)
        if sum(3 if a==1 else -1 for e,a in r)>b:
            R[r] = min(R.get(r,b),b)
    while True:
        old = D.copy()
        for r,b in R.items():
            low = sum(min(a*p for p in D[e]) for e,a in r)
            if low>b: return None,None
            for e,a in r:
                base = low-min(a*p for p in D[e])
                D[e] = tuple(p for p in D[e] if base+a*p<=b)
        if old==D: break
    return D,{r:b for r,b in R.items() if sum(max(a*p for p in D[e]) for e,a in r)>b}

def count(D,R):
    def bc(J,K,x):
        return x.reshape(tuple(len(D[j]) if j in K else 1 for j in J))
    fac = {(e,):np.ones(len(D[e]),np.int64) for e in D}
    for r,b in R.items():
        J = tuple(e for e,a in r)
        good = sum(a*bc(J,(e,),np.array(D[e],np.int8)) for e,a in r)<=b
        fac[J] = fac.get(J,1)*good
    left = set(D)
    while left:
        def sc(e):
            return tuple(sorted(set().union(*(K for K in fac if e in K))))
        e = min(left,key=lambda j:(math.prod(len(D[i]) for i in sc(j)),j))
        J = sc(e)
        t = np.ones(tuple(len(D[j]) for j in J),np.int64)
        for K in list(fac):
            if e in K: t *= bc(J,K,fac.pop(K))
        K = tuple(i for i in J if i!=e)
        fac[K] = fac.get(K,1)*t.sum(axis=J.index(e))
        left.remove(e)
    return int(fac[()])

palette = [x for x in range(128) if x.bit_count()==3]
triples = [J for J in it.combinations(range(12),3)
           if all(not G.has_edge(u,v) for u,v in it.combinations(J,2))]
assert triples

def certify(s,D,R):
    lo = lambda e:2*e+1
    hi = lambda e:2*e+2
    # Keep nine terminal colors fixed, but allow independent choices
    # among all 35 colors at each of the three omitted terminals.
    J = max(triples,key=lambda J:sum(math.log(len(D[e])) for e,(u,v) in enumerate(E)
                                     if e in D and (u in J or v in J)))
    stars = [[(edge(u,v),v) for v in sorted(G[u])] for u in J]
    core = [e for e,(u,v) in enumerate(E) if u not in J and v not in J and e in D]
    with Solver(name="g4") as out, Solver(name="g4") as inn:
        for e,ds in D.items():
            out.add_clause([-lo(e),-hi(e)])
            if 1 not in ds: out.add_clause([-lo(e)])
            if 2 not in ds: out.add_clause([lo(e),hi(e)])
            if 3 not in ds: out.add_clause([-hi(e)])
        for r,b in R.items():
            for vals in it.product(*(D[e] for e,a in r)):
                if sum(a*j for (e,a),j in zip(r,vals))!=b+1: continue
                cl = []
                for (e,a),j in zip(r,vals):
                    if a==1 and j>min(D[e]): cl.append(lo(e) if j==2 else -hi(e))
                    if a==-1 and j<max(D[e]): cl.append(hi(e) if j==2 else -lo(e))
                out.add_clause(cl)
        nv = it.count(1)
        X = [[next(nv) for _ in range(7)] for _ in range(12)]
        def le(xs,k,g=0):
            for sub in it.combinations(xs,k+1):
                inn.add_clause(([-g] if g else [])+[-i for i in sub])
        for xs in X:
            le(xs,3); le([-i for i in xs],4)
        u,v = E[(s&-s).bit_length()-1]
        for j in range(7):
            inn.add_clause([X[u][j] if j<3 else -X[u][j]])
            inn.add_clause([X[v][j] if 3<=j<6 else -X[v][j]])
        guard = {}
        for e,(u,v) in enumerate(E):
            if e not in D:
                for x,y in zip(X[u],X[v]): inn.add_clause([-x,-y])
            else:
                ov = []
                for x,y in zip(X[u],X[v]):
                    z = next(nv); ov.append(z)
                    for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
                for h in (1,2):
                    g = guard[e,"L",h] = next(nv); le([-z for z in ov],7-h,g)
                    g = guard[e,"H",h] = next(nv); le(ov,h,g)

        # A local truth table (at most 3^5 bits) describes precisely
        # which incident labels extend the fixed neighbor colors.
        tables = []
        for star in stars:
            es = [e for e,v in star]
            rows = list(it.product(*(D.get(e,(4,)) for e in es)))
            allbits = (1<<len(rows))-1
            ok = [[sum(1<<i for i,row in enumerate(rows) if 3-row[j]<=r<=4-row[j])
                   for r in range(4)] for j in range(len(es))]
            # For each incident overlap, the corresponding single
            # literal means that the label is INCOMPATIBLE with it.
            tables.append((rows,allbits,ok))
        failure = {e:(-hi(e),lo(e),hi(e),-lo(e)) for e in D}
        gids = it.count(61)
        cache = [{} for _ in J]
        nc = 0
        while out.solve():
            if nc%32==0 and time.monotonic()-start>252:
                return None,nc
            M = set(out.get_model())
            p = [4 if e not in D else 1 if lo(e) in M else 3 if hi(e) in M else 2
                 for e in range(30)]
            assert all(p[e] in D[e] for e in D)
            assert all(sum(a*p[e] for e,a in r)<=b for r,b in R.items())
            req,pref = [],[]
            for e in D:
                j = p[e]
                if j<3: req.append(guard[e,"L",3-j])
                if j>1: req.append(guard[e,"H",4-j])
                if e in core and j==1: pref.append(guard[e,"H",2])
                if e in core and j==3: pref.append(guard[e,"L",1])
            inn.conf_budget(180)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("PRICE FRACTIONALLY",s,"".join(map(str,p)),flush=True)
                return None,nc
            M = set(inn.get_model())
            xs = [sum(1<<j for j,x in enumerate(vs) if x in M) for vs in X]
            assert all(x.bit_count()==3 for x in xs)
            rs = [(xs[u]&xs[v]).bit_count() for u,v in E]
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            cl = [failure[e][rs[e]] for e in core
                  if not all(3-j<=rs[e]<=4-j for j in D[e])]
            for si,star in enumerate(stars):
                rows,allbits,ok = tables[si]
                boxes = {}
                good = 0
                for c in palette:
                    mask = allbits
                    ls = []
                    for j,(e,v) in enumerate(star):
                        r = (xs[v]&c).bit_count()
                        a = ok[j][r]
                        mask &= a
                        if not mask: break
                        if a!=allbits:
                            ls.append(failure[e][r])
                    if mask:
                        good |= mask
                        boxes[mask] = ls
                assert (good >> rows.index(tuple(p[e] for e,v in star)))&1
                if good==allbits: continue
                if good not in cache[si]:
                    g = cache[si][good] = next(gids)
                    used = 0
                    for mask in sorted(boxes,key=int.bit_count,reverse=True):
                        if mask&~used:
                            out.add_clause([-g]+boxes[mask])
                            used |= mask
                    assert used==good
                cl.append(cache[si][good])
            out.add_clause(cl)
            nc += 1
        return nc,nc

done = []
for s,orb in sorted(reps.items()):
    D,R = data(s)
    n = count(D,R) if D is not None else 0
    nc,partial = certify(s,D,R) if n else (0,0)
    if nc is None:
        print("stopped at",s,"partial projected certificates",partial,flush=True)
        break
    done.append((s,orb,n,nc))
    if len(done)<=4 or len(done)%10==0:
        print("completed",len(done),"of 61; S,orbit,eligible profiles,projected certificates",
              done[-1],"seconds",round(time.monotonic()-start,1),flush=True)
print("five-edge minimum-mask branching stratum: exact zero-gap orbits",len(done),
      "labeled skeletons",sum(o for s,o,n,c in done),
      "profiles over representatives",sum(n for s,o,n,c in done),
      "fully labeled eligible profiles",sum(o*n for s,o,n,c in done),
      "extension-region certificates",sum(c for s,o,n,c in done),
      "last representative",done[-1][0] if done else None)
```
