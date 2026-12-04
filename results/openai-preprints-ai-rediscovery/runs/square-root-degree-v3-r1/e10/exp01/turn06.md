```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations_with_replacement
import hashlib, json, math, time, warnings
import numpy as np
from scipy.optimize import linprog, OptimizeWarning

start = time.monotonic()
warnings.filterwarnings("ignore", category=OptimizeWarning)

# Seven active inputs. When {3,4} is forbidden, no pair among 3,4,5,6
# is allowed. At fixed z=(x0,x1,x2) the four-bit restriction is affine
# Boolean, hence constant or a signed dictator. Thus exactly
# f(z,x) = g0(z) + sum_j x_j g_j(z), where the five ternary channels
# have nonzero sets partitioning the eight z's. The channel Walsh zero
# constraints are individually necessary AND sufficient.
V = np.array([[(s >> i).bit_count() for i in range(7)] for s in range(128)])
dn = [sum(1 << int(t) for t in np.flatnonzero(np.all(V <= v, axis=1))) for v in V]
up = [sum(1 << t for t in range(128) if dn[t] >> s & 1) for s in range(128)]
def walk(pool, K):
    yield K
    while pool:
        bit = pool & -pool
        s = bit.bit_length()-1
        pool ^= bit
        yield from walk(pool & ~up[s], K | dn[s])

def integers(xs):
    fs = [Fraction(float(x)).limit_denominator(10000) for x in xs]
    d = math.lcm(*(f.denominator for f in fs))
    return np.array([f.numerator*(d//f.denominator) for f in fs], dtype=np.int64)

rows = []
infeasible = 0
for K in walk(((1 << 128)-1) & ~up[24] & ~dn[64], dn[64]):
    ms = tuple(s for s in range(128) if up[s] & K == 1 << s)
    mi = [s for s in range(128) if dn[s] & ~K == 1 << s]
    H = (V[mi,None,:] - V[np.array(ms)[None,:],:]).reshape(-1,7)
    lp = linprog(np.zeros(7), A_ub=-H, b_ub=-np.ones(len(H)),
                 method="highs-ds", options={"threads":1})
    if lp.success:
        z = integers(lp.x)
        assert np.min(z) >= 0 and np.min(H@z) > 0
        rows.append((K,ms))
    else:
        dl = linprog(np.zeros(len(H)), A_ub=H.T, b_ub=np.zeros(7),
                     A_eq=[np.ones(len(H))], b_eq=[1],
                     method="highs-ds", options={"threads":1})
        assert dl.success
        y = integers(dl.x)
        assert min(y) >= 0 and max(y) > 0 and max(y@H) <= 0
        infeasible += 1
print("exact chamber census with four pairwise incompatible heavy inputs:",
      len(rows), "realizable;", infeasible, "infeasible", flush=True)

W = np.array([[1-2*((s&x).bit_count()%2) for s in range(8)] for x in range(8)])
G = ((np.arange(3**8)[:,None] // (3**np.arange(8))) % 3)-1
Z = G@W
ws = (Z != 0)@(1 << np.arange(8))
ps = (G != 0)@(1 << np.arange(8))

def pareto(points):
    # A vector is discarded only if ONE other attainable vector pays every
    # suffix sum, hence every nonnegative nondecreasing linear objective.
    cand = set(points)
    pairs = sorted(((tuple(sum(w[i:]) for i in range(len(w))),w) for w in cand),
                   reverse=True)
    good = []
    for v,w in pairs:
        if not any(all(a<=b for a,b in zip(v,u)) for u,_ in good):
            good.append((v,w))
    return tuple(w for _,w in good)

@lru_cache(None)
def low(J):
    ans = {}
    for i in np.flatnonzero((ws & ~J) == 0):
        ans.setdefault(int(ps[i]),set()).add(tuple(map(int,abs(Z[i,[1,2,4]]))))
    return tuple((p,pareto(v)) for p,v in ans.items())

@lru_cache(None)
def high(J):
    ans = {}
    for i in np.flatnonzero((ws & ~J) == 0):
        p = int(ps[i])
        ans[p] = max(ans.get(p,0), abs(int(Z[i,0])))
    return ans

@lru_cache(None)
def complete(links, free):
    if not links:
        return ((),) if free==0 else ()
    peaks = high(links[0])
    opts = []
    p = free
    while True:
        if p in peaks:
            opts.extend((peaks[p],)+tail for tail in complete(links[1:],free^p))
        if not p: break
        p = (p-1)&free
    return pareto(opts)

def frontier(K):
    links = tuple((K >> (1 << i)) & 255 for i in range(3,7))
    # Reflecting cheap variables in ALL channels aligns the low coefficients;
    # negating an individual heavy channel aligns its mean independently.
    return pareto(v+w for p,vs in low(K&255) for w in complete(links,255^p) for v in vs)

@lru_cache(None)
def charge(w,Q,d):
    # Q_i/d are mask inclusion marginals. Transfer across zero-Q gaps
    # to the right, and pool any decreasing consecutive aggregate ratios.
    st = []
    b = 0
    for v,q in zip(w,Q):
        b += v
        if not q: continue
        while st and st[-1][0]*q > b*st[-1][1]:
            z,t = st.pop()
            b += z; q += t
        st.append((b,q))
        b = 0
    if b: return False
    L = math.lcm(*(q for _,q in st))
    return d*sum(z*z*(L//q) for z,q in st) <= 64*L

@lru_cache(None)
def qvec(masks):
    return tuple(sum((s>>i)&1 for s in masks) for i in range(7))

solved = Counter()
residue = []
digest = hashlib.sha256()
maxwidth = 0
total_vertices = 0
for K,ms in rows:
    vertices = frontier(K)
    assert vertices
    maxwidth = max(maxwidth,len(vertices))
    total_vertices += len(vertices)
    todo = set(vertices)
    cert = []
    for d in range(1,8):
        for masks in combinations_with_replacement(ms,d):
            if d>1 and math.gcd(*(masks.count(m) for m in set(masks)))>1: continue
            Q = qvec(masks)
            hit = sorted(w for w in todo if charge(w,Q,d))
            if hit:
                cert.append((masks,hit))
                todo.difference_update(hit)
            if not todo: break
        if not todo: break
    deg = max(s.bit_count() for s in ms)
    solved[deg,not todo] += 1
    if todo: residue.append((hex(K),ms,sorted(todo)))
    digest.update(json.dumps((hex(K),vertices,cert),separators=(",",":")).encode()+b"\n")

print("degree : (fully certified, chambers)", {d:(solved[d,True],solved[d,True]+solved[d,False])
       for d in sorted({s[0] for s in solved})})
print("total exact ordered-frontier points:",total_vertices,"largest frontier:",maxwidth)
print("uncertified chambers:",len(residue),"uncertified attainable vectors:",sum(len(r[-1]) for r in residue))
print("first five residuals (K, maximal masks, attainable numerators / 8):",residue[:5])
print("frontier-and-certificate digest:",digest.hexdigest(),"seconds:",round(time.monotonic()-start,1))
```
