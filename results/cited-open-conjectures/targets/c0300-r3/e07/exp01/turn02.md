```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache
from fractions import Fraction
from math import lcm
import base64, zlib
import networkx as nx
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver
from scipy.optimize import linprog

# Close the subfamily with a spanning union of four B's. Contracting
# each B in a connected host gives a connected quotient; first build a
# spanning tree of the quotient, then add all remaining legal edges.
def B():
    g = nx.cycle_graph(8)
    g.add_edges_from([(0,4),(3,7)])
    return g

def g6(g):
    return nx.to_graph6_bytes(g, header=False).strip().decode()

def pack(gs):
    return base64.b85encode(zlib.compress("\n".join(map(g6,gs)).encode(),9)).decode()

def ports(g):
    return [v for v in g if g.degree(v) == 2]

def invariant(g):
    colors = [g.degree(v) for v in range(len(g))]
    for _ in range(5):
        sig = [(colors[v], *sorted(colors[w] for w in g[v])) for v in range(len(g))]
        palette = {s:i for i,s in enumerate(sorted(set(sig)))}
        colors = [palette[s] for s in sig]
    return (g.number_of_edges(), tuple(sorted(Counter(colors).items())),
            tuple(sorted(Counter(tuple(sorted((colors[v],colors[w]))) for v,w in g.edges()).items())))

def extend(previous):
    bank = defaultdict(list)
    allhosts, saturated = [], []
    def visit(g):
        bucket = bank[invariant(g)]
        if any(nx.is_isomorphic(g,h) for h in bucket):
            return
        bucket.append(g)
        allhosts.append(g)
        maximal = True
        for a,b in combinations(ports(g),2):
            if g.has_edge(a,b) or any(t in g[b] for t in g[a]):
                continue
            h = g.copy()
            h.add_edge(a,b)
            if nx.check_planarity(h)[0]:
                maximal = False
                visit(h)
        if maximal:
            saturated.append(g)
    for h in previous:
        for v in ports(h):
            g = nx.disjoint_union(h,B())
            g.add_edge(v,len(h)+1)  # Aut(B) is transitive on its four ports.
            visit(g)
    return allhosts,saturated

levels = [[B()]]
for k in (2,3,4):
    allhosts,saturated = extend(levels[-1])
    levels.append(allhosts)
    print("spanning B^%d"%k, "connected by edge count",
          sorted(Counter(h.number_of_edges() for h in allhosts).items()),
          "edge-maximal", sorted(Counter(h.number_of_edges() for h in saturated).items()), flush=True)
    if k <= 3:
        print("packed connected graph6 catalog", k, pack(allhosts), flush=True)

def maxsets(g):
    adj = [sum(1<<j for j in g[i]) for i in range(len(g))]
    @lru_cache(None)
    def alpha(s):
        if not s:
            return 0
        v = (s & -s).bit_length()-1
        t = s ^ (1<<v)
        return max(alpha(t), 1+alpha(t & ~adj[v]))
    def walk(s,mask):
        if not s:
            yield mask
            return
        v = (s & -s).bit_length()-1
        t = s ^ (1<<v)
        if alpha(t) == alpha(s):
            yield from walk(t,mask)
        u = t & ~adj[v]
        if 1+alpha(u) == alpha(s):
            yield from walk(u,mask | (1<<v))
    s = (1<<len(g))-1
    a = alpha(s)
    ms = list(walk(s,0))
    alpha.cache_clear()
    return a,ms

def mark_screen(arr):
    rows = [int.from_bytes(np.packbits(r,bitorder="little").tobytes(),"little") for r in arr]
    with Solver(name="g3",bootstrap_with=CardEnc.atleast(list(range(1,33)),6).clauses) as sol:
        for i,j in combinations(range(32),2):
            common = rows[i] & rows[j]
            if common:
                for k in range(j+1,32):
                    if common & rows[k]:
                        sol.add_clause([-(i+1),-(j+1),-(k+1)])
        if sol.solve():
            return [x-1 for x in sol.get_model() if 1<=x<=32][:6]

def separator(g,w):
    adj = [sum(1<<j for j in g[i]) for i in range(32)]
    @lru_cache(None)
    def mw(s):
        if not s:
            return 0
        b = s & -s
        t,v = s^b,b.bit_length()-1
        return max(mw(t), w[v]+mw(t & ~adj[v]))
    aw = mw((1<<32)-1)
    if 8*aw < 3*sum(w):
        print("COUNTEREXAMPLE graph6",g6(g),"weights",w,"alpha_w",aw,
              "comparison",8*aw,3*sum(w), flush=True)
        return True
    return False

def balance(g,ms,arr):
    # Every column has sum 12, so Ax=(3/8)1 entails sum(x)=1.
    rng = np.random.default_rng(8192)
    order = rng.permutation(len(ms))
    for k in sorted({min(len(ms),t) for t in (128,512,2048,len(ms))}):
        js = order[:k]
        A = arr[:,js]
        lp = linprog(np.zeros(k), A_eq=A,b_eq=np.full(32,3/8),method="highs-ds")
        if lp.status == 2:
            continue
        assert lp.success, lp.message
        ix = np.flatnonzero(lp.x>1e-10)
        C = A[:,ix].astype("int64")
        p = [Fraction(float(lp.x[i])).limit_denominator(10**8) for i in ix]
        def good():
            d=lcm(*(x.denominator for x in p))
            m=[int(d*x) for x in p]
            return min(m)>=0 and sum(m)==d and all(8*sum(a for a,b in zip(m,r) if b)==3*d for r in C)
        if not good():
            import sympy as sp
            x, free = sp.Matrix(C.tolist()).gauss_jordan_solve(sp.Matrix([sp.Rational(3,8)]*32))
            assert not free.rows
            p = [Fraction(int(y.p),int(y.q)) for y in x]
        assert good()
        return [(ms[js[i]],x) for i,x in zip(ix,p)]
    # Strictly separating signed weights on the maximum-set face. Shift
    # every weight by a constant to make smaller sets unable to dominate.
    dual = linprog([0]*32+[1], A_ub=np.column_stack([arr.T,-np.ones(len(ms))]),
                   b_ub=np.zeros(len(ms)), A_eq=[[1]*32+[0]],b_eq=[1],
                   bounds=[(-1,1)]*32+[(None,None)],method="highs-ds")
    assert dual.success
    for d in (10**5,10**8,10**12):
        w = [round(float(z)*d) for z in dual.x[:32]]
        K = 1+2*sum(map(abs,w))
        if separator(g,[z+K for z in w]):
            return None
    raise ArithmeticError(("uncertified infeasibility",g6(g)))

stats = Counter()
sizes = []
example = None
for g in saturated:
    a,ms = maxsets(g)
    assert a == 12 and len(g)==32 and nx.is_connected(g)
    assert nx.check_planarity(g)[0] and not any(nx.triangles(g).values())
    arr = ((np.asarray(ms,dtype=np.uint64)[None,:] >> np.arange(32,dtype=np.uint64)[:,None]) & 1).astype(np.uint8)
    T = mark_screen(arr)
    if T is not None:
        assert separator(g,[4+int(v in T) for v in range(32)])
        stats["six-mark failure"]+=1
        break
    cert = balance(g,ms,arr)
    if cert is None:
        stats["other weight failure"]+=1
        break
    stats["exact balance"]+=1
    sizes.append(len(ms))
    if example is None or len(cert)<len(example[1]):
        example = g,cert
print("edge-maximal four-block tests",dict(stats),"12-set count range", (min(sizes),max(sizes)) if sizes else None)
if example:
    g,c = example
    d = lcm(*(p.denominator for _,p in c))
    print("example",g6(g),"denominator",d,"(hex mask,numerator)",
          [(f"{m:08x}",int(d*p)) for m,p in c])
```
