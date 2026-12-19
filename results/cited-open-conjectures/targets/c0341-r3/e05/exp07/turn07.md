```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from random import Random
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the remaining explicit degree-9 puncture, splitting by its
# number of odd disk faces. Keep the actual corner set of each odd face.
start = monotonic()
deadline = start + 248
F = [
 (11,12,13,14,25,24,40,41,0),(5,4,15,18,19,29,28,38,26),
 (27,37,43,42,41,40,24,25,14),(0,1,2,3,4,5,6,10,11),
 (26,27,14,13,12,11,10,6,5),(19,18,17,0,8,7,9,23,29),
 (15,20,21,22,31,32,0,17,18),(56,55,35,36,30,16,1,51,34),
 (55,54,53,52,33,32,31,22,21),(4,3,46,45,35,55,21,20,15),
 (38,39,0,41,42,43,37,27,26),(39,38,28,29,23,9,7,8,0),
 (34,44,50,49,48,47,0,57,56),(1,0,47,48,49,50,44,34,51),
 (0,32,33,52,53,54,55,56,57),(3,2,1,16,30,36,35,45,46)]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def add(H,u,v):
    H[u] |= 1<<v
    H[v] |= 1<<u

def levels(H,u,k):
    L = [1<<u]
    for _ in range(k):
        t = 0
        for v in bits(L[-1]):
            t |= H[v]
        L.append(t)
    return L

def oracle(H):
    @lru_cache(maxsize=180000)
    def a(s):
        if not s:
            return 0
        high = -1
        for u in bits(s):
            k = (s&H[u]).bit_count()
            if k < 2:
                return 1+a(s & ~((1<<u)|H[u]))
            if k > high:
                high,piv = k,u
        comp = front = s & -s
        while front:
            t = 0
            for u in bits(front):
                t |= H[u]
            front = t&s&~comp
            comp |= front
        if comp != s:
            return a(comp)+a(s^comp)
        if high==2:
            return s.bit_count()//2
        t = s ^ (1<<piv)
        return max(a(t),1+a(t & ~H[piv]))
    return a

H = [0]*58
paths = {}
for P in F:
    for i,u in enumerate(P):
        if u and P[i-1]:
            add(H,u,P[i-1])
    if 0 in P:
        i = P.index(0)
        Q = P[i+1:]+P[:i]
        paths[Q[0]] = Q
R = []
v = v0 = min(paths)
while paths:
    Q = paths.pop(v)
    R.extend(Q[:-1])
    v = Q[-1]
assert v==v0 and len(R)==63
n = len(R)
full = (1<<58)-2
ring = (1<<n)-1
alternating = sum(1<<j for j in range(0,n,2))
reach = [levels(H,u,6) for u in range(58)]
loc,ends,idx,groups = [],[],{},[]
for i,j in combinations(range(n),2):
    u,v = sorted((R[i],R[j]))
    if u==v or (H[u]|reach[u][6]) & (1<<v):
        continue
    e = u,v
    if e not in idx:
        idx[e] = len(ends)
        ends.append(e)
        groups.append([])
    h = idx[e]
    groups[h].append(len(loc))
    loc.append((i,j,h))
bycorner = {(i,j):k for k,(i,j,h) in enumerate(loc)}
N = len(ends)
assert N==799
rimverts = sorted(set(R))
# Translate positional masks to original vertices quickly, including slits.
chunks = []
for k in range(0,n,8):
    tab = [0]
    for v in R[k:k+8]:
        tab += [z | (1<<v) for z in tab]
    chunks.append(tab)
def project(m):
    s = 0
    for tab in chunks:
        s |= tab[m&255]
        m >>= 8
    return s

alpha = oracle(H)
def marktable(o):
    # For ANY choice of one distinct corner per odd face, delete the marked
    # vertices. Between marks the boundary colors alternate. Every new chord
    # not incident to a mark must join different colors (count odd faces on
    # one side). Independently price both sides with all off-rim vertices.
    killer = []
    hist = Counter()
    for M in combinations(range(n),o):
        mark = sum(1<<i for i in M)
        col = alternating
        for i in M:
            col ^= ring ^ ((1<<i)-1)
        b = max(alpha(full & ~project(mark|col)),
                alpha(full & ~project(mark|(ring^col))))
        hist[b] += 1
        if b>=25:
            killer.append(M)
    print("odd faces",o,"exact parity-side maxima:",sorted(hist.items()),
          "blocking mark choices",len(killer),flush=True)
    return killer

def run(o,endtime):
    killers = marktable(o)
    rng = Random(501+o)
    stats = Counter()
    with Solver(name='g4') as S:
        nv = N
        def alloc(k=1):
            nonlocal nv
            nv += k
            return list(range(nv-k+1,nv+1))
        def card(lits,bound,lower=False):
            nonlocal nv
            E = (CardEnc.atleast if lower else CardEnc.atmost)(
                lits=lits,bound=bound,top_id=nv,encoding=EncType.seqcounter)
            nv = max(nv,E.nv)
            S.append_formula(E.clauses)
        def xor(a,b,c):
            for x,y in product((False,True),repeat=2):
                S.add_clause([(-a if x else a),(-b if y else b),c if x^y else -c])
        X = [alloc(n) for _ in range(o)]
        for f,A in enumerate(X):
            card(A,9,True)
            # q>=18; excess over 9 per odd and 4 per even face <=23-5o.
            card(A,9+23-5*o)
            cum = A[0]
            for z in A[1:]:
                nxt, = alloc()
                xor(cum,z,nxt)
                cum = nxt
            S.add_clause([cum])
            if f:
                for i in range(n):
                    S.add_clause([-A[i]]+X[f-1][:i+1])
        for M in killers:
            for P in permutations(M):
                S.add_clause([-X[f][p] for f,p in enumerate(P)])
        # Two distinct faces have disjoint convex interiors in the cut-open
        # polygon. Along both closed sides of a separating diagonal only its
        # two endpoints can be common corners.
        for f,g in combinations(range(o),2):
            side,change = alloc(n),alloc(n)
            card(change,2)
            for i in range(n):
                S.add_clause([change[i],side[i-1],-side[i]])
                S.add_clause([change[i],-side[i-1],side[i]])
                S.add_clause([-X[f][i],side[i-1],side[i]])
                S.add_clause([-X[g][i],-side[i-1],-side[i]])
        # A prospective odd face must walk around its corners using actual
        # eligible sides. Interior and exterior presence tests are shared by
        # all chords. An empty open arc between selected corners forces an edge.
        empty, = alloc()
        S.add_clause([-empty])
        intervals = []
        for A in X:
            E = {}
            for i in range(n):
                last = empty
                for l in range(1,n):
                    j = (i+l)%n
                    E[i,j] = last
                    if l<n-1:
                        if last==empty:
                            last = A[j]
                        else:
                            z, = alloc()
                            S.add_clause([-last,z])
                            S.add_clause([-A[j],z])
                            S.add_clause([-z,last,A[j]])
                            last = z
            intervals.append(E)
            for i,j in combinations(range(n),2):
                if j-i in (1,n-1) or (i,j) in bycorner:
                    continue
                S.add_clause([-A[i],-A[j],E[i,j]])
                S.add_clause([-A[i],-A[j],E[j,i]])
        S.conf_budget(500)
        preliminary = S.solve_limited()
        print("odd faces",o,"face/mark master:",preliminary,flush=True)
        if preliminary is False:
            return "EXACT UNSAT (corner sets alone)"

        avar = [0]*len(loc)
        for h,gg in enumerate(groups,1):
            if len(gg)==1:
                avar[gg[0]] = h
            else:
                zz = alloc(len(gg))
                for k,z in zip(gg,zz):
                    avar[k] = z
                    S.add_clause([-z,h])
                S.add_clause([-h]+zz)
                for a,b in combinations(zz,2):
                    S.add_clause([-a,-b])
        for k,(i,j,h) in enumerate(loc):
            z = avar[k]
            inside = []
            for A,E in zip(X,intervals):
                a,b = E[i,j],E[j,i]
                S.add_clause([-z,-a,-b])
                S.add_clause([-A[i],-A[j],a,z])
                S.add_clause([-A[i],-A[j],b,z])
                inside.append(a)
            for signs in product((0,1),repeat=o):
                if (sum(signs)+j-i+1)%2:
                    S.add_clause([-z]+[-w if s else w for w,s in zip(inside,signs)])
        card(list(range(1,N+1)),18,True)
        card(list(range(1,N+1)),(59-5*o)//2)
        for k,(i,j,_) in enumerate(loc):
            for l in range(k):
                p,q,_ = loc[l]
                if i<p<j<q or p<i<q<j:
                    S.add_clause([-avar[k],-avar[l]])
        D = [[[next((l for l in range(p,6,2) if reach[u][l]&(1<<v)),99)
               for v in range(58)] for u in range(58)] for p in (0,1)]
        for h,(u,v) in enumerate(ends):
            for l in range(h):
                a,b = ends[l]
                if min(D[0][u][a]+D[1][v][b],D[1][u][a]+D[0][v][b],
                       D[0][u][b]+D[1][v][a],D[1][u][b]+D[0][v][a])<=5:
                    S.add_clause([-h-1,-l-1])

        seen = set()
        def traces(T,tries):
            a = oracle(T)
            A = a(full)
            if A>=25:
                for _ in range(tries):
                    order = rimverts.copy()
                    rng.shuffle(order)
                    s = full
                    for u in order:
                        if a(s ^ (1<<u))>=25:
                            s ^= 1<<u
                    cut = tuple(h+1 for h,(u,v) in enumerate(ends)
                                if s&(1<<u) and s&(1<<v))
                    if cut not in seen:
                        seen.add(cut)
                        S.add_clause(list(cut))
            a.cache_clear()
            return A
        best = traces(H,250)
        while monotonic()<endtime:
            S.conf_budget(600)
            result = S.solve_limited()
            if result is False:
                print("case",o,"stats",dict(stats),"trace clauses",len(seen),
                      "best legal alpha encountered",best,flush=True)
                return "EXACT UNSAT"
            if result is None:
                stats["conflict_budgets"] += 1
                continue
            stats["models"] += 1
            model = {v for v in S.get_model() if v>0}
            facebits = [sum(1<<i for i,v in enumerate(A) if v in model) for A in X]
            Q = H.copy()
            for i,j,h in loc:
                arc = ((1<<j)-1)^((1<<(i+1))-1)
                other = ring ^ (arc|(1<<i)|(1<<j))
                if any(B&arc and B&other for B in facebits):
                    continue
                if (sum(bool(B&arc) for B in facebits)+j-i+1)%2==0:
                    add(Q,*ends[h])
            if traces(Q,16)>=25:
                stats["face_geometry_survivor"] += 1
            chosen = [k for k,z in enumerate(avar) if z in model]
            rng.shuffle(chosen)
            T = H.copy()
            used = {}
            kept = []
            for k in chosen:
                i,j,h = loc[k]
                u,v = ends[h]
                L = levels(T,u,6)
                if (1<<v)&L[6]:
                    clause = {-h-1}
                    w = v
                    for t in range(5,-1,-1):
                        z = next(bits(L[t]&T[w]))
                        e = used.get((min(w,z),max(w,z)))
                        if e is not None:
                            clause.add(-e-1)
                        w = z
                    S.add_clause(list(clause))
                    stats["walk_cuts"] += 1
                else:
                    used[u,v] = h
                    kept.append((i,j))
                    add(T,u,v)
            A = traces(T,10)
            best = min(best,A)
            if A<=24:
                g = next(ell for ell in range(3,58,2)
                         if any(levels(T,u,ell)[-1]&(1<<u) for u in range(1,58)))
                assert g>=9
                print("CANDIDATE vertices 1..57, edge list",
                      [(u,v) for u in range(1,58) for v in bits(T[u]) if u<v],
                      "rim",R,"chosen corners",kept,"n,A,odd girth,score",
                      57,A,g,171-7*A,flush=True)
                return "CANDIDATE"
        print("case",o,"stats",dict(stats),"trace clauses",len(seen),
              "best legal alpha encountered",best,flush=True)
        return "UNRESOLVED (time budget)"

# m=63+q and alpha<=24 forces m>=81. The disk length sum gives
# 63+2q>=4(q+1)+5o, so exactly one or three odd disk faces are possible.
for o,limit in [(1,start+53),(3,deadline)]:
    status = run(o,limit)
    print("degree 9, odd disk faces",o,status,flush=True)
    if status=="CANDIDATE":
        break
```
