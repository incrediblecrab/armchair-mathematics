```python
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import lcm
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Check whether the parity obstruction can be the *first* fractional failure.
# An adjacent pair, or an edge added between ports at distance >=3, forbids
# that pair. Identifying cofacial ports at distance 2 with no length-3 path
# makes their indicators equal without creating a triangle or degree 4.
local = Counter()
for m in range(1,5):
    V = range(m)
    ns = [frozenset(s) for k in (1,2) for s in combinations(V,k)]
    edges = list(combinations(V,2))
    for N in product(ns,repeat=3):
        if set.union(*(set(s) for s in N)) != set(V):
            continue
        if not all(N[i]&N[j] for i,j in combinations(range(3),2)):
            continue
        # Three pairwise intersecting sets of size <=2 have union of size <=4.
        for mask in range(1<<len(edges)):
            E = {e for j,e in enumerate(edges) if mask>>j&1}
            if any(set(e)<=s for s in N for e in E):
                continue
            if any(sum(v in s for s in N)+sum(v in e for e in E)>3 for v in V):
                continue
            if any(all(e in E for e in combinations(t,2)) for t in combinations(V,3)):
                continue
            folds = sum(not any(tuple(sorted((a,b))) in E for a in N[i] for b in N[j])
                        for i,j in combinations(range(3),2))
            assert folds >= 1
            local[m,folds] += 1
print("pairwise-distance-two local configurations (labeled neighbors, labeled ports):",
      dict(sorted(local.items())),flush=True)

# Exact cut check for self-coupling a 3-port trace to a disjoint copy.
# Up-sets U test mu(U) <= mu(complement-image of U). With equal marginals,
# q_i-q_{complement i} is independent of the singleton i.
cuts = Counter()
for u in range(1,255):
    S = {s for s in range(8) if u>>s&1}
    if all(t in S for s in S for t in range(8) if s&t==s):
        k = sum(s.bit_count()==2 for s in S)-sum(s.bit_count()==1 for s in S)
        cuts[k] += 1
assert set(cuts)=={0,1,2,3}
print("nontrivial up-sets by (#doubletons - #singletons):",dict(sorted(cuts.items())),
      flush=True)

# Independent census: all connected pieces, including leaves, cutvertices
# and non-Hamiltonian pieces. Canonical labeling by equitable refinement and
# individualization; only interchangeable twins are skipped when branching.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def canon(A):
    n = len(A)
    def rec(P):
        while True:
            Q = []
            for cell in P:
                if cell & (cell-1) == 0:
                    Q.append(cell)
                    continue
                groups = {}
                for v in bits(cell):
                    k = tuple((A[v]&c).bit_count() for c in P)
                    groups[k] = groups.get(k,0) | (1<<v)
                Q.extend(groups[k] for k in sorted(groups))
            if len(Q)==len(P):
                break
            P = Q
        if len(P)==n:
            return bytes(sum(((A[c.bit_length()-1]&d)!=0)<<j
                             for j,d in enumerate(P[:i])) % 256
                         for i,c in enumerate(P)) if n<=8 else tuple(
                sum(((A[c.bit_length()-1]&d)!=0)<<j for j,d in enumerate(P[:i]))
                for i,c in enumerate(P))
        i = min((i for i,c in enumerate(P) if c & (c-1)),
                key=lambda i:(P[i].bit_count(),i))
        candidates = []
        for v in bits(P[i]):
            if any((A[v]^A[w]) & ~((1<<v)|(1<<w)) == 0 for w in candidates):
                continue
            candidates.append(v)
        return min(rec(P[:i]+[1<<v,P[i]^(1<<v)]+P[i+1:]) for v in candidates)
    return rec([(1<<n)-1])

def nxg(A):
    g = nx.Graph()
    g.add_nodes_from(range(len(A)))
    g.add_edges_from((v,w) for v,row in enumerate(A) for w in bits(row) if w<v)
    return g

def extend(level):
    out,nonplanar = {},set()
    for A in level:
        n = len(A)
        spare = [i for i,a in enumerate(A) if a.bit_count()<3]
        for k in (1,2,3):
            for T in combinations(spare,k):
                tm = sum(1<<v for v in T)
                if any(A[v]&tm for v in T):
                    continue
                B = tuple(a|(((tm>>v)&1)<<n) for v,a in enumerate(A))+(tm,)
                key = canon(B)
                if key not in out and key not in nonplanar:
                    if nx.check_planarity(nxg(B))[0]:
                        out[key] = B
                    else:
                        nonplanar.add(key)
    return list(out.values())

def rat(x):
    z = [F(float(t)).limit_denominator(10**6) for t in x]
    d = lcm(*(v.denominator for v in z))
    return d,np.array([int(d*v) for v in z],dtype=object)

def solve(A,odd):
    n = len(A)-1
    r = linprog(-odd,A_eq=A,b_eq=[1]+[3/8]*n,method="highs-ds")
    if not r.success:
        return None,r.message
    sel = np.flatnonzero(r.x>0)
    d,x = rat(r.x[sel])
    assert min(x)>=0 and np.array_equal(8*(A[:,sel]@x),
                                        np.array([8*d]+[3*d]*n,dtype=object))
    e,y = rat(-r.eqlin.marginals)
    assert np.all(y@A >= e*odd.astype(object))
    value = F(int(odd[sel]@x),d)
    assert value == F(int(8*y[0]+3*sum(y[1:])),8*e)
    return value,(sel,x,d,y.tolist(),e)

def census():
    start = monotonic()
    level = [(0,)]
    for n in range(1,12):
        hist = Counter()
        best,witness,tights = None,None,0
        for h,A in enumerate(level):
            T0 = list(combinations([i for i,a in enumerate(A) if a.bit_count()<=2],3))
            if not T0:
                continue
            g = nxg(A)
            autos = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
            I = [0]
            for i,a in enumerate(A):
                I += [s|(1<<i) for s in I if not s&a]
            alpha = max(s.bit_count() for s in I)
            tight = 8*alpha==3*n
            if tight:
                I = [s for s in I if s.bit_count()==alpha]
            mat = np.array([[1]*len(I)]+[[(s>>v)&1 for s in I] for v in range(n)],
                           dtype=np.int8)
            for T in T0:
                if min(tuple(sorted(f[v] for v in T)) for f in autos)!=T:
                    continue
                cap = g.copy()
                cap.add_edges_from((n,v) for v in T)
                if not nx.check_planarity(cap)[0]:
                    continue
                tm = sum(1<<i for i in T)
                odd = np.array([(s&tm).bit_count()%2 for s in I],dtype=np.int8)
                value,cert = solve(mat,odd)
                if value is None:
                    print("INFEASIBLE FLAG",list(g.edges()),T,cert,flush=True)
                    return
                sel,x,d,y,e = cert
                if best is None or value<best:
                    best = value
                    witness = (list(g.edges()),T,alpha,[(I[j],int(k)) for j,k in zip(sel,x)],
                               d,y,e)
                if value<F(1,8):
                    print("CERTIFIED STRICT HIT",value,witness,flush=True)
                    return
                hist[value] += 1
                tights += tight
            if monotonic()-start>260:
                print("partial",n,h+1,len(level),sum(hist.values()),dict(hist),
                      "minimum",best,witness,flush=True)
                return
        print("order",n,"hosts",len(level),"cofacial marked orbits",sum(hist.values()),
              "tight",tights,"exact optima",{str(k):v for k,v in sorted(hist.items())},
              "minimum certificate",witness,flush=True)
        if n<11:
            level = extend(level)

census()
```
