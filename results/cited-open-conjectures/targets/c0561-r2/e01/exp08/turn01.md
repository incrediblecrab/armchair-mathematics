```python
from itertools import combinations
from math import comb, factorial, prod
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

def local_cost(x):
    a = (x & 3).bit_count()
    return a + ((x >> 2) ^ int(a == 2))

# Check the missing-trace rule for every local inspection, including the empty one.
for S in range(8):
    inspected = S & 3
    target = inspected | ((S & 4) if inspected != 3 else 0)
    assert min(local_cost(x) for x in range(8) if x & S == target) == S.bit_count()

def histograms(t):
    for cuts in combinations(range(t + 5), 5):
        p = (-1,) + cuts + (t + 5,)
        yield tuple(b - a - 1 for a, b in zip(p, p[1:]))

def make_network(t, s):
    n = 3*t + s
    H = list(histograms(t))
    index = {h:i for i,h in enumerate(H)}
    m = len(H)*(s + 1)
    source, sink = 2*m, 2*m+1
    rows, cols = [], []
    weights, costs = [], []
    charge = (0, 1, 1, 2, 3, 2)  # index 2*a+b
    for i,h in enumerate(H):
        successors = []
        for j,c in enumerate(h):
            if not c:
                continue
            for k in ([j+1] if j % 2 == 0 else []) + ([j+2] if j < 4 else []):
                g = list(h)
                g[j] -= 1
                g[k] += 1
                successors.append(index[tuple(g)])
        w = factorial(t) * 2**(h[2]+h[3]) // prod(factorial(c) for c in h)
        q = sum(a*b for a,b in zip(h,charge))
        for r in range(s+1):
            u = i*(s+1)+r
            weights.append(w*comb(s,r))
            costs.append(q+r)
            rows.append(m+u); cols.append(u)  # transit even when inadmissible
            for j in successors:
                rows.append(u); cols.append(m+j*(s+1)+r)
            if r < s:
                rows.append(u); cols.append(m+u+1)
    assert [sum(w for w,q in zip(weights,costs) if q == k)
            for k in range(n+1)] == [comb(n,k) for k in range(n+1)]
    inf = 1 << n  # n <= 30, safe for scipy's integer flow implementation
    fixed = len(rows)
    rows.extend([source]*m); cols.extend(range(m))
    rows.extend(range(m,2*m)); cols.extend([sink]*m)
    rows, cols = np.array(rows), np.array(cols)
    caps = np.empty(len(rows), dtype=np.int32)
    caps[:fixed] = inf
    weights, costs = np.array(weights,dtype=np.int64), np.array(costs)
    def solve(d):
        w = weights*(costs <= d)
        caps[fixed:fixed+m] = w
        caps[fixed+m:] = w
        G = csr_matrix((caps,(rows,cols)),shape=(sink+1,sink+1))
        G.eliminate_zeros()
        f = maximum_flow(G,source,sink)
        opt = int(w.sum()) - int(f.flow_value)
        bound = comb(n,d)
        if opt > bound:
            residual = G-f.flow
            residual.eliminate_zeros()
            reach = set(breadth_first_order(residual,source,directed=True,
                                            return_predecessors=False).tolist())
            chosen = [u for u in range(m) if w[u] and u in reach and m+u not in reach]
            assert sum(int(w[u]) for u in chosen) == opt
            print("COUNTEREXAMPLE (t,s,n,d,opt,bound):", (t,s,n,d,opt,bound))
            print("Profiles (histogram in 00,01,10,11,20,21 order; tail rank):",
                  [(H[u//(s+1)],u%(s+1)) for u in chosen], flush=True)
        return opt
    return solve

# Independent uncompressed inclusion-poset check on two triples and a tail bit.
def concrete_width(t,s,d):
    n = 3*t+s
    A = [x for x in range(1<<n)
         if sum(local_cost((x>>(3*j))&7) for j in range(t))
         + (x>>(3*t)).bit_count() <= d]
    m = len(A)
    edges = ([(2*m,i) for i in range(m)] + [(m+i,2*m+1) for i in range(m)]
             + [(i,m+j) for i,x in enumerate(A) for j,y in enumerate(A)
                if x != y and x & y == x])
    rr,cc = zip(*edges)
    G = csr_matrix((np.ones(len(rr),dtype=np.int32),(rr,cc)),shape=(2*m+2,2*m+2))
    return m-int(maximum_flow(G,2*m,2*m+1).flow_value)

check = make_network(2,1)
small = [(d,check(d),concrete_width(2,1,d)) for d in range(1,5)]
assert all(a==b for _,a,b in small)
print("Local trace checks: 8/8. Concrete checks (d,profile,concrete):",small,flush=True)

start = monotonic()
results = []
stop = False
for n in range(10,31):
    for t in range(1,n//3+1):
        s = n-3*t
        ds = [d for d in range(4,(n-2)//2+1) if s < 2*d-1]
        if not ds:
            continue
        solve = make_network(t,s)
        for d in ds:
            opt = solve(d)
            bound = comb(n,d)
            results.append((t,s,n,d,opt,bound))
            if opt > bound or monotonic()-start > 235:
                stop = True
                break
        if stop:
            break
    if stop:
        break
    print("Completed n =",n,"cumulative cases =",len(results),flush=True)

print("Cases, strict deficits, ties, excesses:",len(results),
      sum(o<b for *_,o,b in results),sum(o==b for *_,o,b in results),
      sum(o>b for *_,o,b in results))
print("Closest by ratio for each t: (t,s,n,d,opt,bound)")
for t in sorted({z[0] for z in results}):
    print(max((z for z in results if z[0]==t),key=lambda z:Fraction(z[-2],z[-1])))
print("Tail-free slices at d=4 and at maximal nontrivial d:",
      [z for z in results if z[1]==0 and z[3] in (4,(z[2]-2)//2)])
print("Minimum additive deficit:", min(z[-1]-z[-2] for z in results))
```
