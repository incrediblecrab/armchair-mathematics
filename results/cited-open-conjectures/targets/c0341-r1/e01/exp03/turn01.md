```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import lcm

import networkx as nx
import numpy as np
from scipy.optimize import linprog

def core(name):
    rim = [(i, (i+1) % 4) for i in range(4)]
    if name == "oct":
        edges = rim + [(i, h) for h in (4, 5) for i in range(4)]
    else:
        edges = (rim + [(i, 4+i) for i in range(4)]
                 + [((i+1) % 4, 4+i) for i in range(4)]
                 + [(4+i, 4+(i+1) % 4) for i in range(4)])
    E = [tuple(sorted(e)) for e in edges]
    idx = {e:i for i,e in enumerate(E)}
    G = nx.Graph(E)
    perms = []
    for p in nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter():
        perms.append(tuple(idx[tuple(sorted((p[u], p[v])))] for u,v in E))
    cycles = []
    def walk(path):
        start, u = path[0], path[-1]
        for v in G[u]:
            if v == start and len(path) >= 3 and path[1] < u:
                row = [0]*len(E)
                for a,b in zip(path, path[1:] + [start]):
                    row[idx[tuple(sorted((a,b)))]] = 1
                cycles.append(row)
            elif v > start and v not in path:
                walk(path+[v])
    for v in sorted(G):
        walk([v])
    return E, perms, np.array(cycles, dtype=np.int16)

@lru_cache(None)
def facial(n, total, ell):
    if n == 0:
        return ((),) if total == 0 else ()
    return tuple((v,)+rest
                 for v in range(4, total-4*(n-1)+1)
                 if v % 2 == 0 or v >= ell
                 for rest in facial(n-1, total-v, ell))

def make_batches(name, k):
    D, ell = 2*k-1, 2*k+3
    if name == "oct":
        halves = defaultdict(list)
        for a in product(range(1,D+1), repeat=4):
            f = [1+a[i]+a[(i+1)%4] for i in range(4)]
            if all(v%2 == 0 or v >= ell for v in f):
                halves[sum(a)].append((a, sum(v%2 for v in f)))
        def batches(L):
            for h in sorted(halves):
                for a, o in halves[h]:
                    rows = [(1,)*4+a+b for b,p in halves.get(L-4-h, ())
                            if o+p >= 4]
                    if rows:
                        yield np.array(rows, dtype=np.int16)
        return batches

    def batches(L):
        # f: four triangles incident to top rim edges, then bottom square.
        # g: four triangles incident to bottom rim edges. Sum(g) = L-4.
        gs = [(g, sum(x%2 for x in g)) for g in facial(4,L-4,ell)]
        for f in facial(5,L,ell):
            ft, fb = f[:4], f[4]
            if ft != min(tuple(ft[(j+sg*i)%4] for i in range(4))
                         for j in range(4) for sg in (-1,1)):
                continue
            o = sum(x%2 for x in f)
            good = [g for g,p in gs if o+p >= 4]
            if not good:
                continue
            ranges = [range(max(1,v-1-D), min(D,v-2)+1) for v in ft]
            aa = np.array(list(product(*ranges)), dtype=np.int16)
            if not aa.size:
                continue
            bb = np.array(ft, dtype=np.int16)-1-aa
            adj = bb + np.roll(aa,-1,axis=1)
            for g in good:
                cc = np.array(g, dtype=np.int16)-adj
                ok = ((cc>=1) & (cc<=D)).all(axis=1)
                if ok.any():
                    c = cc[ok]
                    assert (c.sum(axis=1) == fb).all()
                    yield np.hstack((np.ones((len(c),4),dtype=np.int16),
                                     aa[ok],bb[ok],c))
    return batches

def sample(name, k, E, perms, cycles):
    ell = 2*k+3
    nf = 8 if name == "oct" else 10
    # Four or more odd faces cost >= ell each; all other faces cost >= 4.
    low = (4*ell+(nf-4)*4)//2
    batches = make_batches(name,k)
    chosen = {}
    for L in range(low, 5+(len(E)-4)*(2*k-1)):
        for rows in batches(L):
            sums = rows @ cycles.T
            og = np.where(sums%2 != 0, sums, 30000).min(axis=1)
            for row, girth in zip(rows[og>=ell], og[og>=ell]):
                assert sum(map(int,row)) == L and girth != 30000
                d = tuple(map(int,row))
                canon = min(tuple(d[i] for i in p) for p in perms)
                assert canon[:4] == (1,)*4
                chosen[canon] = int(girth)
                if len(chosen) == 32:
                    return chosen
    return chosen

def integerize(values):
    q = [Fraction(float(x)).limit_denominator(1000000) for x in values]
    den = lcm(*(x.denominator for x in q))
    return np.array([int(x*den) for x in q], dtype=object), den

def exact_lp(E, d, k):
    # Normalize each vertex marginal to 1 and minimize total palette mass t.
    # A two-step path can replace t-2 units. This also tests the requested
    # fixed-total LP: rescale by k and add unused mass to the empty mask.
    n = 1+max(max(e) for e in E)
    N = 1 << n
    bits = np.array([[(m>>v)&1 for m in range(N)] for v in range(n)])
    both = np.array([bits[u]*bits[v] for u,v in E])
    A = np.zeros((n+1,N+1), dtype=int)
    A[0,:N], A[0,N], A[1:,:N] = 1, -1, bits
    b = np.array([0]+[1]*n)
    U = np.zeros((len(E),N+1),dtype=int)
    h = []
    for j,length in enumerate(d):
        s = length//2
        U[j,:N] = both[j] if length%2 else -both[j]
        U[j,N] = -s
        h.append(-2*s if length%2 else -1-2*s)
    h = np.array(h)
    obj = np.array([0]*N+[1])
    r = linprog(obj,A_ub=U,b_ub=h,A_eq=A,b_eq=b,bounds=(0,None),
                method="highs-ds")
    assert r.success, r.message
    X,P = integerize(r.x)
    Y,Q = integerize(list(r.eqlin.marginals)+list(r.ineqlin.marginals))
    y,z = Y[:len(b)],Y[len(b):]
    assert (X>=0).all() and (A@X == b*P).all() and (U@X<=h*P).all()
    assert (z<=0).all() and (A.T@y+U.T@z <= obj*Q).all()
    assert X[-1]*Q == (b@y+h@z)*P
    chi = Fraction(X[-1],P)
    if k*chi <= 2*k+1:
        mass = k*X[:-1]
        mass[0] += (2*k+1)*P-k*X[-1]
        assert (mass>=0).all() and sum(mass)==(2*k+1)*P
        assert (bits@mass == k*P).all()
        for length,overlap in zip(d,both@mass):
            s = length//2
            assert (overlap<=s*P if length%2 else overlap>=(k-s)*P)
    return chi, P, [(m,int(x)) for m,x in enumerate(X[:-1]) if x]

for name in ("oct","anti"):
    E, perms, cycles = core(name)
    print("CORE", name, "cycles",len(cycles),"automorphisms",len(perms),
          "edge order",E,flush=True)
    for k in (3,4):
        chosen = sample(name,k,E,perms,cycles)
        print("SAMPLE",name,k,"by total",sorted(Counter(map(sum,chosen)).items()),
              "by odd girth",sorted(Counter(chosen.values()).items()),flush=True)
        results = []
        for d in chosen:
            chi,P,support = exact_lp(E,d,k)
            results.append((chi,d,P,support))
            if k*chi > 2*k+1:
                print("OBSTRUCTION",name,k,d,str(chi),flush=True)
        if results:
            top = max(x[0] for x in results)
            example = next(x for x in results if x[0]==top)
            print("EXACT",name,k,[(str(q),c) for q,c in sorted(
                      Counter(x[0] for x in results).items())],
                  "max example: chi, lengths, denominator, mask counts",
                  str(top),*example[1:],flush=True)
```
