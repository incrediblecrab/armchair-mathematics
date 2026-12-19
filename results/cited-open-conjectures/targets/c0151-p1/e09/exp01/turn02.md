```python
from itertools import combinations
from functools import lru_cache
from math import prod, factorial
import numpy as np
import networkx as nx
import sympy as sp

names = r"""Isiu^AX{?
I]l}f`iw_
I]l}fbaBw
IMl~fQipW
IMd~fQiJW
IMk|fRFx_
IMl~fQiDw
IMl^fRFz?
IMl}fRFy_
Ikl~FaNl_
IMl~fRFi_
IKk}fRF\_
IKl\fRF\_
IMd~fRFj_
IMl~fRFsO
IMl~fRFho
IKl~fRFTo
IMl~fRDhg
IMlne^gVG
IMl~E^gUg
I]dne]kV?""".split()
ids = [tuple(i for i in range(10) if s >> i & 1) for s in range(1024)]
x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.ZZ)
one = sp.Poly(1, x, domain=sp.ZZ)

def det(a):
    sign = prev = 1
    n = len(a)
    for k in range(n-1):
        if not a[k][k]:
            j = next((i for i in range(k+1,n) if a[i][k]), None)
            if j is None:
                return 0
            a[k], a[j] = a[j], a[k]
            sign = -sign
        v = a[k][k]
        for i in range(k+1,n):
            u = a[i][k]
            for j in range(k+1,n):
                a[i][j] = (v*a[i][j] - u*a[k][j]) // prev
        prev = v
    return sign*a[-1][-1]

@lru_cache(None)
def basis(r):
    a, out = one, []
    for k in range(r+1):
        out.append(a*(factorial(r)//factorial(k)))
        a *= X-k
    return out

def rank_fiber(terms, b, j):
    # All positive weights proportional to (b_0,...,x,...,b_9).
    # Subtract column j to restrict to the tangent space at normalized w.
    # Row k scales by (sum w)^(1-k), which does not affect the rank.
    columns = [i for i in range(10) if i != j]
    coeff = []
    for row in terms:
        a, d = [0]*10, [0]*10
        for I, h in row:
            v = h * prod(b[i] for i in I if i != j)
            if j in I:
                a[j] += v
                for i in I:
                    if i != j:
                        d[i] += v//b[i]
            else:
                for i in I:
                    a[i] += v//b[i]
        coeff.append([(a[i]-a[j], d[i]) for i in columns])
    r = len(coeff)
    vals = [[[u+t*v for u,v in row] for row in coeff] for t in range(r+1)]
    g = sp.Poly(0,x,domain=sp.ZZ)
    for cols in combinations(range(9),r):
        y = [det([[row[i] for i in cols] for row in mat]) for mat in vals]
        if not any(y):
            continue
        p = sp.Poly(0,x,domain=sp.ZZ)
        for B in basis(r):
            p += B*y[0]
            y = [v-u for u,v in zip(y,y[1:])]
        while p.eval(0) == 0:
            p = p.exquo(X)
        g = sp.gcd(g,p.primitive()[1])
        if g.degree() == 0:
            return 0
    if g.is_zero:
        return -1
    return len(g.intervals(inf=0))

for gi, name in enumerate(names):
    rng = np.random.default_rng(814813+gi)
    G = nx.from_graph6_bytes(name.encode())
    A = nx.to_numpy_array(G,nodelist=list(range(10)),dtype=np.int64)
    H = [sum(1<<int(j) for j in np.flatnonzero(row)) for row in A]
    edges = list(G.edges())
    L,R = np.array(edges).T
    indep = [not any(H[i]&s for i in ids[s]) for s in range(1024)]
    @lru_cache(None)
    def color(s,k):
        if k == 1 or indep[s]:
            return indep[s]
        t = s
        while t:
            if (t & (s & -s)) and indep[t] and color(s^t,k-1):
                return True
            t = (t-1)&s
        return False

    maximal, independent_cuts, supports = [], [], []
    for s,I in enumerate(ids):
        if color(s,3):
            if all(not color(s|1<<i,3) for i in ids[1023^s]):
                maximal.append(s)
            if indep[1023^s]:
                independent_cuts.append(s)
        classes = sorted({s & ~H[i] for i in I})
        if len(classes)==3 and sum(t.bit_count() for t in classes)==len(I):
            supports.append([ids[t] for t in classes])
    cuts = maximal + independent_cuts
    lost = np.array([[not ((s>>u)&(s>>v)&1) for u,v in edges] for s in cuts],
                    dtype=np.int64).T
    batches = []
    for parts in supports:
        B = rng.integers(1,14,(72,10))
        for I in parts:
            T = rng.integers(55,83,72)
            for k,t in enumerate(T):
                B[k,list(I)] = 1+rng.multinomial(int(t)-len(I),
                                                  rng.dirichlet(np.ones(len(I))))
        batches.append(B)
    W = np.vstack(batches)
    diverse = np.sum(np.diff(np.sort(W,axis=1),axis=1)!=0,axis=1)>=4
    W = W[diverse & (W.max(1)>4*W.min(1))]
    n = W.sum(1)
    ew = W[:,L]*W[:,R]
    P = 2*ew.sum(1)
    e = ew@lost
    D = 4*n[:,None]**2-6*P[:,None]-6*e
    J = 4*n[:,None]**2*D[:,len(maximal):]+81*e[:,len(maximal):]**2
    hard = (D.max(1)<0) & (J.max(1)<0)
    # At a violating stationary point, (S_+^2)_ii/w_i = p > 4/9.
    # Since S_+^2 <= S^2, this requires every normalized degree > 4/9.
    margin = 9*(W@A).min(1)-4*n
    order = np.lexsort((np.arange(len(W)),-margin/n,~hard))
    selected = order[:12]
    rows = {}
    for I in ids[1:]:
        h = (-1)**len(I)*det([[int(A[i,j]) for j in I] for i in I])
        if h:
            rows.setdefault(len(I),[]).append((I,h))
    terms = [rows[k] for k in sorted(rows)]
    roots, sample = [], None
    for z,ind in enumerate(selected):
        b = list(map(int,W[ind]))
        j = (z+gi)%10
        nr = rank_fiber(terms,b,j)
        roots.append(nr)
        if sample is None:
            sample = (b,j,nr)
    print(name, "hard", int(hard.sum()), "degree-survivors", int((hard&(margin>0)).sum()),
          "hard fibers", int(hard[selected].sum()), "entire fibers pruned", roots.count(0),
          "isolated positive rank candidates", sum(max(0,k) for k in roots),
          "identically deficient", roots.count(-1), "first (b,j,count)", sample, flush=True)
```
