```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
from time import monotonic
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Solver

# Enumerate the pieces H for which adding xy makes a 3-connected cubic
# plane graph. Its dual is a simple triangulation; deleting xy must destroy
# every triangle. No choice of a particular outer face is required.
start = monotonic()

def faces(R):
    for u,row in enumerate(R):
        for i,v in enumerate(row):
            w = row[(i+1)%len(row)]
            if u < min(v,w):
                yield u,v,w

def rooted(R,u,v,s):
    order = [u]
    ids = {u:0}
    anchors = [v]
    code = bytearray()
    for a,b in zip(order,anchors):
        row = R[a]
        k = row.index(b)
        code.append(len(row))
        for i in range(len(row)):
            z = row[(k+s*i)%len(row)]
            if z not in ids:
                ids[z] = len(order)
                order.append(z)
                anchors.append(a)
            code.append(ids[z])
    assert len(order)==len(R)
    return bytes(code)

def canon(R):
    deg = list(map(len,R))
    keys = [(deg[v],tuple(sorted(deg[z] for z in row))) for v,row in enumerate(R)]
    freq = Counter(keys)
    best = min(freq,key=lambda k:(freq[k],k))
    darts = [(u,v) for u,row in enumerate(R) if keys[u]==best for v in row]
    least = min(keys[v] for u,v in darts)
    return min(rooted(R,u,v,s) for u,v in darts if keys[v]==least for s in (1,-1))

def grow(level):
    out = {}
    for R in level:
        n = len(R)
        threes = {i for i,row in enumerate(R) if len(row)==3}
        for face in faces(R):
            if 1+len(threes.difference(face)) > 2:
                continue
            T = list(R)
            for j,u in enumerate(face):
                row = R[u]
                i = row.index(face[(j+1)%3])+1
                T[u] = row[:i]+(n,)+row[i:]
            T.append(face)
            T = tuple(T)
            out.setdefault(canon(T),T)
        for v,row in enumerate(R):
            d = len(row)
            for i,j in combinations(range(d),2):
                k = j-i
                if min(k,d-k)<2 or min(k,d-k)>3:
                    continue
                a,b = row[i],row[j]
                if threes.difference((a,b)):
                    continue
                T = list(R)
                T[v] = row[j:]+row[:i+1]+(n,)
                T.append(row[i:j+1]+(v,))
                for z in row[i:j+1]:
                    old = R[z]
                    p = old.index(v)
                    mid = (n,v) if z==a else (v,n) if z==b else (n,)
                    T[z] = old[:p]+mid+old[p+1:]
                T = tuple(T)
                if min(map(len,T)) < min(k,d-k)+2:
                    continue
                out.setdefault(canon(T),T)
    return out.values()

# Completeness of this pruning: remove a degree-three vertex if present.
# In the parent, no two degree-three vertices are adjacent unless it is K4,
# so facial insertion cannot decrease their count beyond that base case.
# Otherwise contract an edge at a minimum-degree (4 or 5) vertex with only
# two common neighbors: chords of its cyclic link are noncrossing and
# leave an ear. Contraction produces at most two degree-three vertices.
def marked(R):
    F = list(faces(R))
    sides = {}
    for i,face in enumerate(F):
        for u,v in combinations(sorted(face),2):
            sides.setdefault((u,v),[]).append(i)
    assert len(F)==2*len(R)-4 and all(len(p)==2 for p in sides.values())
    P = nx.Graph()
    P.add_nodes_from(range(len(F)))
    P.add_edges_from(sides.values())
    assert all(d==3 for v,d in P.degree())
    threes = {i for i,r in enumerate(R) if len(r)==3}
    seen = set()
    for (u,v),(x,y) in sides.items():
        if threes.difference((u,v)):
            continue
        key = min(rooted(R,a,b,s) for a,b in ((u,v),(v,u)) for s in (1,-1))
        if key in seen:
            continue
        seen.add(key)
        H = P.copy()
        H.remove_edge(x,y)
        if not any(nx.triangles(H).values()):
            yield H,x,y

def sat_extremes(H,x,y,lo,hi):
    # Three colors at each vertex from a palette of eight. At least three
    # suffice internally, since surplus colors may be removed.
    var = lambda v,i: 1+8*v+i
    clauses = [[var(v,i) for i in S] for v in H for S in combinations(range(8),6)]
    clauses += [[-var(u,i),-var(v,i)] for u,v in H.edges for i in range(8)]
    def fix(v,C):
        return [var(v,i) if i in C else -var(v,i) for i in range(8)]
    clauses += [[a] for a in fix(x,{0,1,2})]
    with Solver(name='g4',bootstrap_with=clauses) as solver:
        for t in (lo,hi):
            C = set(range(t)) | set(range(3,6-t))
            if not solver.solve(assumptions=fix(y,C)):
                return False
            pos = set(z for z in solver.get_model() if z>0)
            col = [set(i for i in range(8) if var(v,i) in pos) for v in range(len(H))]
            assert all(len(c)>=3 for c in col) and all(not col[u]&col[v] for u,v in H.edges)
            assert len(col[x]&col[y])==t and len(col[x])==len(col[y])==3
    return True

def rat(vals):
    return np.array([Q(float(x)).limit_denominator(10**7) for x in vals],dtype=object)

def columns(G,x,y):
    # Maximal on the interior for each of the four terminal patterns.
    masks = []
    interior = set(G)-{x,y}
    for T in ((),(x,),(y,),(x,y)):
        allowed = interior.difference(*(set(G[v]) for v in T))
        base = sum(1<<v for v in T)
        if not allowed:
            masks.append(base)
        else:
            for I in nx.find_cliques(nx.complement(G.subgraph(allowed))):
                masks.append(base+sum(1<<v for v in I))
    order = [x,y]+sorted(interior)
    A = ((np.array(masks)[None,:] >> np.array(order)[:,None]) & 1)
    return np.vstack([np.ones(len(masks),dtype=int),A])

def exact_lp(G,x,y):
    A = columns(G,x,y)
    b = [8]+[3]*len(G)
    c = A[1]*A[2]
    out = []
    for sign in (1,-1):
        r = linprog(sign*c,A_eq=A[:3],b_eq=b[:3],A_ub=-A[3:],b_ub=-np.array(b[3:]),
                    method="highs-ds")
        if r.status==2:
            return None
        assert r.success,r.message
        J = np.flatnonzero(r.x>0)
        p = rat(r.x[J])
        dual = rat(np.r_[r.eqlin.marginals,-r.ineqlin.marginals])
        m = A[:,J]@p
        assert min(p)>=0 and all(m[:3]==b[:3]) and all(m[3:]>=b[3:])
        assert min(dual[3:])>=0 and all(dual@A<=sign*c)
        t = c[J]@p
        assert sign*t==dual@b
        out.append(t)
    return tuple(out)

def obstruction(H,x,y,length):
    K = H.copy()
    if length:
        nx.add_path(K,[x,*range(len(K),len(K)+length-1),y])
    assert nx.check_planarity(K)[0] and max(dict(K.degree()).values())==3
    assert not any(nx.triangles(K).values())
    sets = list(nx.find_cliques(nx.complement(K)))
    A = np.array([[int(v in I) for v in range(len(K))] for I in sets])
    r = linprog(-np.ones(len(K)),A_ub=A,b_ub=np.ones(len(sets)),method='highs-ds')
    assert r.success,r.message
    z = rat(r.x)
    d = lcm(*(v.denominator for v in z))
    w = [int(v*d) for v in z]
    alpha = max(sum(w[v] for v in I) for I in sets)
    assert min(w)>=0 and 8*alpha<3*sum(w)
    print("STRICT",x,y,length,sorted(K.edges()),w,sum(w),alpha,3*sum(w)-8*alpha,flush=True)
    raise SystemExit

R4 = ((1,2,3),(0,3,2),(0,1,3),(0,2,1))
level = [R4]
for m in range(5,16):
    level = grow(level)
    shapes = Counter(sum(len(row)==3 for row in R) for R in level)
    print("dual order",m,"triangulations by degree-three count",sorted(shapes.items()),
          "elapsed",round(monotonic()-start,1),flush=True)
    hist = Counter()
    deviations = Counter()
    done = 0
    eligible = shapes[0]+shapes[1]
    for R in level:
        if sum(len(row)==3 for row in R)>1:
            continue
        for H,x,y in marked(R):
            # A common neighbor forces 8t>=1; an x-y path of length 3
            # forces 8t<=2. Otherwise use the trivial bounds 0 and 3.
            lo = int(bool(set(H[x]) & set(H[y])))
            hi = 2 if any(H.has_edge(a,b) for a in H[x] for b in H[y]) else 3
            if sat_extremes(H,x,y,lo,hi):
                L,U = lo,hi
            else:
                sol = exact_lp(H,x,y)
                if sol is None:
                    obstruction(H,x,y,0)
                L,U = sol
                deviations[lo,hi,L,U] += 1
                if deviations[lo,hi,L,U]==1:
                    print("fallback",len(H),"local",lo,hi,"actual",str(L),str(U),
                          "g6",nx.to_graph6_bytes(H,header=False).strip().decode(),x,y,flush=True)
                if U<1 or L>2:
                    obstruction(H,x,y,2 if U<1 else 3)
            hist[L,U] += 1
        done += 1
        if monotonic()-start>255:
            break
    print("pieces order",2*m-4,"parents processed",done,"/",eligible,"classes",sum(hist.values()),
          "exact (8L,8U):count",sorted((str(a),str(b),k) for (a,b),k in hist.items()),
          "LP fallbacks",sum(deviations.values()),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>165:
        break
```
