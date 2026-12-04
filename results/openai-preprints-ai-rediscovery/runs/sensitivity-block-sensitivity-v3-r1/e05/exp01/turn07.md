```python
import numpy as np
from fractions import Fraction as F
from collections import Counter
from scipy.optimize import linprog

# At t=1 the rank-five bound leaves only M=1 for a violation.
# At t=2 it leaves only M=2, u0=1. Independently solve the integer
# multiplicity problems for these caps and for the larger box (2,2).
# Choose a basis among the actual columns: in that basis the table on
# the ordinary cube already has sensitivity at most two.
def extend(tables, width):
    masks = np.array([m for m,_,_ in tables], dtype=np.uint64)
    sat = np.array([s for _,s,_ in tables], dtype=np.uint64)
    out = []
    for lo, sl, nl in tables:
        delta = masks ^ np.uint64(lo)
        for j in np.flatnonzero((delta & (sat | np.uint64(sl))) == 0):
            hi, sh, nh = tables[j]
            d = lo ^ hi
            # s marks degree two; n marks positive degree.
            out.append((lo | (hi << width),
                        sl | (d & nl) | ((sh | (d & nh)) << width),
                        nl | d | ((nh | d) << width)))
    return out

def core_reps(tables, r):
    N = 1 << r
    low = [sum(1 << x for x in range(N) if not (x >> i & 1)) for i in range(r)]
    def translate(m,a):
        while a:
            b = a & -a
            z = low[b.bit_length()-1]
            m = ((m & z) << b) | ((m >> b) & z)
            a -= b
        return m
    # Quotient periods first. Every quotient table occurs at its own
    # lower rank, since the nonzero image columns still contain a basis.
    unseen = {m for m,_,_ in tables if not m&1 and
              all(translate(m,a) != m for a in range(1,N))}
    full = len(unseen)
    swaps = []
    for i in range(r-1):
        b = 1 << i
        L = low[i+1] & ~low[i]
        swaps.append((L,L<<b,b))
    reps = []
    while unseen:
        m = min(unseen)
        reps.append(m)
        unseen.remove(m)
        stack = [m]
        while stack:
            z = stack.pop()
            for l,h,b in swaps:
                w = (z & ~(l|h)) | ((z & l)<<b) | ((z & h)>>b)
                if w in unseen:
                    unseen.remove(w)
                    stack.append(w)
    return reps,full

def pack(m,cols):
    n = len(cols)
    syn = [0]
    mins = []
    for u in range(1,1<<n):
        b = u & -u
        syn.append(syn[u-b] ^ cols[b.bit_length()-1])
        if (m >> syn[u]) & 1 and not any(v & u == v for v in mins):
            mins.append(u)
    A = np.array([[(v>>i)&1 for v in mins] for i in range(n)])
    sol = linprog(-np.ones(len(mins)), A_ub=A, b_ub=np.ones(n), method="highs")
    assert sol.success
    w = [F(float(z)).limit_denominator(10**6) for z in sol.x]
    p = [F(float(-z)).limit_denominator(10**6) for z in sol.ineqlin.marginals]
    assert min(w)>=0 and min(p)>=0
    assert all(sum(w[j] for j in np.flatnonzero(row))<=1 for row in A)
    assert all(sum(p[i] for i in np.flatnonzero(col))>=1 for col in A.T)
    assert sum(w)==sum(p)
    return sum(w)

caps = ((1,1),(1,2),(2,2))
best = {c:F(0) for c in caps}
example = {}
tables = [(0,0,0),(1,0,0)]
for r in range(1,7):
    N = 1<<r
    tables = extend(tables,N//2)
    reps,full = core_reps(tables,r)
    counts = Counter()
    local = {c:F(0) for c in caps}
    for m in reps:
        x = np.arange(N)
        # Python shifts here also cover the high bit of a 64-bit table.
        g = np.array([(m>>int(j))&1 for j in x],dtype=np.int8)
        D = (g[x[:,None]^x[None,:]] != g[:,None]).astype(np.int8)
        basis = [1<<i for i in range(r)]
        deg = D[:,basis].sum(axis=1)
        cache = {}
        for cap in caps:
            u0,u1 = cap
            left = np.where(g,u1,u0)-deg
            if min(left)<0: continue
            def visit(left,cols,lo):
                ok = ~D[left==0].any(axis=0)
                ok[0] = False
                if not ok.any():
                    # Only maximal multiplicities matter by monotonicity.
                    key = tuple(cols)
                    if key not in cache: cache[key] = pack(m,cols)
                    q = cache[key]
                    counts[cap] += 1
                    local[cap] = max(local[cap],q)
                    if q>best[cap]:
                        best[cap]=q
                        example[cap]=(r,hex(m),cols.copy())
                    return
                for a in np.flatnonzero(ok[lo:])+lo:
                    visit(left-D[:,a],cols+[int(a)],int(a))
            visit(left,basis,1)
    print("rank",r,"cube tables",len(tables),"normalized period-free",full,
          "basis-permutation classes",len(reps),"maximal profiles",
          [counts[c] for c in caps],"max q",[str(local[c]) for c in caps])
print("exact maxima by (u0,u1):",[(c,str(best[c]),example[c]) for c in caps])
```
