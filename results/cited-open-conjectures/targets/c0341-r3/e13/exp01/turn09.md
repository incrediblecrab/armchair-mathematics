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
signed = [(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(c)),
           9*((f.bit_count()-1)//2))
          for c in cycles for f in range(1,1<<len(c)) if f.bit_count()%2]

def specialize(D):
    R = {}
    for terms,b in signed:
        r = []
        for e,a in terms:
            if len(D[e])==1: b-=a*D[e][0]
            else: r.append((e,a))
        r = tuple(sorted(r))
        if sum(max(a*j for j in D[e]) for e,a in r)>b:
            R[r] = min(R.get(r,b),b)
    while True:
        old = D.copy()
        for r,b in R.items():
            low = sum(min(a*j for j in D[e]) for e,a in r)
            if low>b: return None,None
            for e,a in r:
                base = low-min(a*j for j in D[e])
                D[e] = tuple(j for j in D[e] if base+a*j<=b)
        if D==old: break
    return D,{r:b for r,b in R.items() if sum(max(a*j for j in D[e]) for e,a in r)>b}

palette = [x for x in range(128) if x.bit_count()==3]
triples = [J for J in it.combinations(range(12),3)
           if all(not G.has_edge(u,v) for u,v in it.combinations(J,2))]

def cover(D,R,limit):
    with Solver(name="g4") as out, Solver(name="g4") as inn:
        # g(e,j) means p_e >= j, for j=2,3,4.
        ge = lambda e,j:3*e+j-1
        for e,ds in D.items():
            for j in range(2,5):
                if j<=min(ds): out.add_clause([ge(e,j)])
                if j>max(ds): out.add_clause([-ge(e,j)])
                if j<4: out.add_clause([-ge(e,j+1),ge(e,j)])
        for r,b in R.items():
            for vs in it.product(*(D[e] for e,a in r)):
                if sum(a*j for (e,a),j in zip(r,vs))!=b+1: continue
                cl = []
                for (e,a),j in zip(r,vs):
                    if a==1 and j>min(D[e]): cl.append(-ge(e,j))
                    if a==-1 and j<max(D[e]): cl.append(ge(e,j+1))
                out.add_clause(cl)

        nv = it.count(1)
        X = [[next(nv) for _ in range(7)] for _ in range(12)]
        def le(xs,k,g=0):
            for sub in it.combinations(xs,k+1):
                inn.add_clause(([-g] if g else [])+[-i for i in sub])
        for xs in X:
            le(xs,3); le([-i for i in xs],4)
        u,v = E[next(e for e in D if D[e]==(4,))]
        for j in range(7):
            inn.add_clause([X[u][j] if j<3 else -X[u][j]])
            inn.add_clause([X[v][j] if 3<=j<6 else -X[v][j]])
        guard = {}
        for e,(u,v) in enumerate(E):
            ov = []
            for x,y in zip(X[u],X[v]):
                z = next(nv); ov.append(z)
                for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
            for h in (1,2):
                g = guard[e,"L",h] = next(nv); le([-z for z in ov],7-h,g)
            for h in (0,1,2):
                g = guard[e,"H",h] = next(nv); le(ov,h,g)
            if D[e]==(4,): inn.add_clause([guard[e,"H",0]])
        # A certificate fixes all but an independent triple. On each
        # of its three stars we allow any color, not just the SAT color.
        weights = [math.log2(len(D[e])) for e in range(30)]
        triples_by_score = sorted(triples,key=lambda J:-sum(
            weights[e] for e,(u,v) in enumerate(E) if u in J or v in J))
        J = triples_by_score[0]
        core = [e for e,(u,v) in enumerate(E) if u not in J and v not in J]
        stars = [[(edge(u,v),v) for v in sorted(G[u])] for u in J]
        failure = {}
        for e in D:
            for r in range(4):
                js = [p for p in D[e] if 3-p<=r<=4-p]
                if not js: continue
                ls = []
                if min(js)>min(D[e]): ls.append(-ge(e,min(js)))
                if max(js)<max(D[e]): ls.append(ge(e,max(js)+1))
                failure[e,r] = tuple(ls)
        tables = []
        for star in stars:
            rows = list(it.product(*(D[e] for e,v in star)))
            allbits = (1<<len(rows))-1
            ok = [[sum(1<<i for i,row in enumerate(rows) if 3-row[j]<=r<=4-row[j])
                   for r in range(4)] for j in range(len(star))]
            tables.append((rows,allbits,ok))
        cache = [{} for j in J]
        gid = it.count(91)
        nc = 0
        hist = Counter()
        while out.solve():
            if nc%32==0 and time.monotonic()>limit:
                return "unfinished",nc,hist
            M = set(out.get_model())
            p = [1+sum(ge(e,j) in M for j in (2,3,4)) for e in range(30)]
            assert all(p[e] in D[e] for e in D)
            assert all(sum(a*p[e] for e,a in r)<=b for r,b in R.items())
            req,pref = [],[]
            for e,j in enumerate(p):
                if j<=2: req.append(guard[e,"L",3-j])
                if j>=2: req.append(guard[e,"H",4-j])
                if e in core and j==1: pref.append(guard[e,"H",2])
                if e in core and j==3: pref.append(guard[e,"L",1])
            inn.conf_budget(180)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("NEEDS FRACTIONAL PRICING", "".join(map(str,p)),flush=True)
                return "candidate",nc,hist
            M = set(inn.get_model())
            xs = [sum(1<<j for j,x in enumerate(vs) if x in M) for vs in X]
            rs = [(xs[u]&xs[v]).bit_count() for u,v in E]
            assert all(x.bit_count()==3 for x in xs)
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            cl = [lit for e in core for lit in failure[e,rs[e]]]
            for i,star in enumerate(stars):
                rows,allbits,ok = tables[i]
                boxes = {}
                good = 0
                for c in palette:
                    mask = allbits
                    ls = []
                    for j,(e,v) in enumerate(star):
                        r = (xs[v]&c).bit_count()
                        mask &= ok[j][r]
                        if not mask: break
                        ls.extend(failure[e,r])
                    if mask:
                        good |= mask
                        boxes[mask] = ls
                assert (good>>rows.index(tuple(p[e] for e,v in star)))&1
                if good==allbits: continue
                if good not in cache[i]:
                    g = cache[i][good] = next(gid)
                    used = 0
                    for mask in sorted(boxes,key=int.bit_count,reverse=True):
                        if mask&~used:
                            out.add_clause([-g]+boxes[mask])
                            used |= mask
                    assert used==good
                cl.append(cache[i][good])
            out.add_clause(cl)
            nc+=1
            hist[p.count(4)]+=1
        return "all",nc,hist

# Here S is NOT fixed: every other edge anywhere may become a unit.
# These domains cover all icosahedral profiles with the stated degree
# at terminal 0, up to its dihedral stabilizer.
ng = sorted(G[0])
todo = [(5,tuple(ng)),(4,tuple(ng[:-1]))]
three = {}
for U in it.combinations(ng,3):
    typ = sum(G.has_edge(u,v) for u,v in it.combinations(U,2))
    three.setdefault(typ,U)
todo += [(3,U) for typ,U in sorted(three.items())]
for n,U in todo:
    if time.monotonic()-start>244: break
    t = time.monotonic()
    D = {e:((4,) if (u==0 and v in U) else (1,2,3) if u==0 else (1,2,3,4))
         for e,(u,v) in enumerate(E)}
    D,R = specialize(D)
    print("unit neighbors",U,"other unit edges unrestricted; domain widths",
          dict(Counter(map(len,D.values()))),"nontrivial rows",len(R),flush=True)
    status,nc,h = cover(D,R,min(start+250,t+(110 if n==5 else 145)))
    print("degree",n,"unit neighbors",U,"status",status,"regions",nc,
          "seed histogram by TOTAL units",sorted(h.items()),
          "seconds",round(time.monotonic()-t,1),flush=True)
    if status=="candidate": break
```
