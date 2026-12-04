```python
import itertools as it, time
from functools import lru_cache
import numpy as np
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v): return ix[min(u,v),max(u,v)]

# Degree-three center, with the two nonunit spokes nonconsecutive.
a,b = 0,3
Y = [2,6,4,10,9]
X = [1,5,11,7,8]
exc = (0,2)
reg = (1,3,4)
D = {e:(1,2,3,4) for e in range(30)}
for i,x in enumerate(X): D[edge(a,x)] = (1,2,3) if i in exc else (4,)
D[edge(X[3],X[4])] = (1,)
rim = [edge(X[i],X[(i+1)%5]) for i in range(5)]
sp = [edge(b,y) for y in Y]
step = [(edge(y,Y[(i+1)%5]),edge(y,X[i]),edge(X[i],Y[(i+1)%5]))
        for i,y in enumerate(Y)]
assert len(set(rim+sp+[edge(a,x) for x in X]+list(it.chain.from_iterable(step))))==30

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
R = {}
for c in cycles:
    for f in range(1,1<<len(c)):
        if not f.bit_count()%2: continue
        r = []; h = 9*((f.bit_count()-1)//2)
        for j,e in enumerate(c):
            z = 1 if f>>j&1 else -1
            if len(D[e])==1: h -= z*D[e][0]
            else: r.append((e,z))
        r = tuple(sorted(r))
        if sum(max(z*p for p in D[e]) for e,z in r)>h:
            R[r] = min(R.get(r,h),h)

P = [s for s in range(128) if s.bit_count()==3]
A = 7
V = np.array([[(u&v).bit_count() for v in P] for u in P])
ok = [None]+[(3-p<=V)&(V<=4-p) for p in range(1,5)]
walk = [np.eye(35,dtype=bool)]
for _ in range(8): walk.append(walk[-1]@(V==0))
assert all(np.array_equal(walk[2*p]&walk[9-2*p],ok[p]) for p in range(1,5))
def fits(r,p): return 3-p<=r<=4-p

@lru_cache(None)
def partition(*sets):
    cells = [c for bits in it.product((0,1),repeat=len(sets))
             if (c:=sum(1<<j for j in range(7) if all((x>>j&1)==v
                                                    for x,v in zip(sets,bits))))]
    groups = {}
    for i,y in enumerate(P):
        groups.setdefault(tuple((y&c).bit_count() for c in cells),[]).append(i)
    return list(groups.values())

# A template either prescribes the OUTSIDE part H=C\A of an exceptional
# mediator, leaving C's inside bits free, or uses * (-1). At a * both
# rim labels must agree, say j, and we allow every C with |C\A|=4-j.
# Such a C is compatible with EVERY regular mediator: those are exactly
# the triples omitting one of the four outside colors.
allH = [-1]+[h for h in range(0,128,8) if h.bit_count()<=3]
def cellkey(hs):
    return tuple(h==-1 for h in hs),tuple(sum(
        all(h==-1 or (h>>v&1)==j for h,j in zip(hs,js)) for v in range(3,7))
        for js in it.product((0,1),repeat=2))
template = {}
for H in it.product(allH,repeat=2):
    template.setdefault(cellkey(H),H)
templates = sorted(template.values(),key=lambda H:(sum(h!=-1 for h in H),H))
print("nonconsecutive exceptional spokes; outside-part template orbits",len(templates),
      flush=True)

@lru_cache(None)
def model(H):
    sets = tuple(h for h in H if h!=-1)
    opts = []
    for i in range(5):
        e0 = step[i]
        if i in exc:
            k = exc.index(i); h = H[k]
            es = e0+(edge(a,X[i]),)+((rim[i],) if h==-1 else ())
            cs = [(j,((A&c).bit_count(),)+( (4-(c&~A).bit_count(),) if h==-1 else ()))
                  for j,c in enumerate(P) if h==-1 or c&~A==h]
        else:
            aa = [(rim[i-1],H[exc.index((i-1)%5)])] if (i-1)%5 in exc else []
            if (i+1)%5 in exc: aa.append((rim[i],H[exc.index((i+1)%5)]))
            aa = [(e,h) for e,h in aa if h!=-1]
            es = e0+tuple(e for e,h in aa)
            cs = [(j,tuple((c&h).bit_count() for e,h in aa))
                  for j,c in enumerate(P) if not c&A]
        opts.append((es,tuple(cs),i in exc and H[exc.index(i)]==-1))
    types = []
    for bs in partition(A,*sets):
        bi = bs[0]
        for zs in partition(A,*sets,P[bi]):
            zi = zs[0]
            L = partition(A,*sets,P[bi],P[zi])
            types.append((len(L),bi,zi))
    return opts,sorted(types)

@lru_cache(maxsize=24000)
def local(cs,star,labels):
    p,q,r,*tail = labels
    cols = [j for j,vals in cs if all(
        (v==s if star and k==1 else fits(v,s)) for k,(v,s) in enumerate(zip(vals,tail)))]
    if not cols: return np.zeros((35,35),dtype=bool)
    return ok[p] & (ok[q][:,cols] @ ok[r][cols,:])

def choose(p):
    for H in templates:
        if any(h==-1 and p[rim[i-1]]!=p[rim[i]] for i,h in zip(exc,H)): continue
        opts,types = model(H)
        mats = [local(cs,star,tuple(p[e] for e in es)) for es,cs,star in opts]
        if not all(m.any() for m in mats): continue
        diagonal = {}
        for _,bi,zi in types:
            if bi not in diagonal:
                reach = np.diag(ok[p[sp[0]]][bi])
                for i,M in enumerate(mats):
                    reach = reach @ M
                    reach &= ok[p[sp[(i+1)%5]]][bi][None,:]
                diagonal[bi] = reach.diagonal()
            if diagonal[bi][zi]: return H,bi,zi
    return None

def OR(xs):
    a = 0
    for z in xs: a |= z
    return a

@lru_cache(None)
def labelmask(d,k,s,equal=False):
    return sum(1<<t for t,js in enumerate(it.product(range(1,5),repeat=d))
               if (js[k]==s if equal else fits(s,js[k])))

@lru_cache(maxsize=160)
def maskmat(cs,star,d):
    L = [[labelmask(d,k,v) for v in range(4)] for k in range(d)]
    cv = []
    for j,vals in cs:
        fixed = (1<<(4**d))-1
        for k,v in enumerate(vals):
            fixed &= labelmask(d,k+3,v,star and k==1)
        cv.append((j,fixed))
    return [[L[0][int(V[u,v])] & OR(
        L[1][int(V[u,j])] & L[2][int(V[v,j])] & fix for j,fix in cv)
        for v in range(35)] for u in range(35)]

def run(which,deadline):
    with Solver(name="g4") as out:
        ids = it.count(1)
        def new(): return next(ids)
        eq = {(e,p):new() for e in D for p in range(1,5)}
        for e in D:
            out.add_clause([eq[e,p] for p in D[e]])
            for p,q in it.combinations(range(1,5),2): out.add_clause([-eq[e,p],-eq[e,q]])
        ge = {}
        for e in D:
            for j in (2,3,4):
                h = ge[e,j] = new()
                for p in D[e]: out.add_clause([-eq[e,p],h if p>=j else -h])
        for r,h in R.items():
            for vs in it.product(*(D[e] for e,z in r)):
                if sum(z*j for (e,z),j in zip(r,vs))!=h+1: continue
                out.add_clause([(-ge[e,j] if z==1 else ge[e,j+1]) for (e,z),j in zip(r,vs)
                                if (z==1 and j>min(D[e])) or (z==-1 and j<max(D[e]))])
        more = [eq[e,4] for e in D if len(D[e])>1 and 4 in D[e]]
        top = new()
        for how,k in [(CardEnc.atleast,2),(CardEnc.atmost,5)]:
            cnf = how(more,bound=k,top_id=top,encoding=1)
            top = cnf.nv
            for cl in cnf.clauses: out.add_clause(cl)
        ids = it.count(top+1)
        balanced = []
        for i,yes in zip(exc,which):
            g = new(); balanced.append(g)
            for p in range(1,5):
                for q in range(1,5):
                    out.add_clause([-eq[rim[i-1],p],-eq[rim[i],q],g if p==q else -g])
            out.add_clause([g if yes else -g])

        @lru_cache(None)
        def pred(es,m):
            if not m: return 0
            if m==(1<<(4**len(es)))-1: return -1
            stride = 4**(len(es)-1); sub = (1<<stride)-1
            hh = [pred(es[1:],(m>>(j*stride))&sub) for j in range(4)]
            if len(set(hh))==1: return hh[0]
            g = new()
            for j,h in enumerate(hh,1):
                if h: out.add_clause([-eq[es[0],j],g]+([-h] if h!=-1 else []))
            return g
        def imply(ls,g):
            if 0 not in ls: out.add_clause([-h for h in ls if h!=-1]+([g] if g else []))
        def spoke(i,r): return pred((sp[i],),labelmask(1,0,r))
        def exclude(H,bi,zi):
            L = partition(A,*(h for h in H if h!=-1),P[bi],P[zi])
            z, = [i for i,l in enumerate(L) if zi in l]
            assert L[z]==[zi]
            rs = [int(V[bi,l[0]]) for l in L]
            seed = new()
            imply([spoke(0,rs[z])]+[balanced[k] for k,h in enumerate(H) if h==-1],seed)
            cur = {z:seed}
            for i,(es,cs,star) in enumerate(model(H)[0]):
                mat = maskmat(cs,star,len(es))
                nxt = {}
                for j in (range(len(L)) if i<4 else [z]):
                    spj = spoke(i+1,rs[j]) if i<4 else -1
                    target = new() if i<4 else 0
                    if i<4: nxt[j] = target
                    for u,source in cur.items():
                        m = OR(mat[L[u][0]][v] for v in L[j])
                        assert all(OR(mat[w][v] for v in L[j])==m for w in L[u][1:])
                        if m: imply((spj,source,pred(es,m)),target)
                cur = nxt
        chosen = set()
        while time.monotonic()<deadline:
            out.conf_budget(12000)
            sat = out.solve_limited()
            if sat is None: continue
            if not sat:
                print("EXACT ZERO balanced flags",which,"types",len(chosen),
                      "outside templates used",len(set(H for H,bi,zi in chosen)),
                      "seconds since start",round(time.monotonic()-start,1),flush=True)
                pred.cache_clear()
                return
            M = set(out.get_model())
            p = [next(j for j in D[e] if eq[e,j] in M) for e in range(30)]
            assert 5<=p.count(4)<=8 and all(sum(z*p[e] for e,z in r)<=h for r,h in R.items())
            sig = choose(p)
            if sig is None:
                print("UNRESTRICTED (7:3) FAILURE; PRICE FRACTIONALLY",
                      "".join(map(str,p)),flush=True)
                return
            assert sig not in chosen
            chosen.add(sig)
            exclude(*sig)
            if len(chosen) in (1,10,40,100,200):
                print("flags",which,"types",len(chosen),"seed","".join(map(str,p)),
                      "elapsed",round(time.monotonic()-start,1),flush=True)
        print("unfinished balanced flags",which,"verified types",len(chosen),flush=True)
        pred.cache_clear()

# Reflection exchanges the two exceptions, so only three patterns matter.
for flags,allocation in [((True,True),65),((True,False),105),((False,False),155)]:
    if time.monotonic()-start>247: break
    run(flags,min(start+250,time.monotonic()+allocation))
```
