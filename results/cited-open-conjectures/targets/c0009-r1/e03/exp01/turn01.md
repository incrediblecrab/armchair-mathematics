```python
from itertools import combinations, product
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
n = 21
V = range(n)
edges = list(combinations(V, 2))
sizes = [s for s in product(range(3, 7), repeat=4) if sum(s) == n]
assert len(sizes) == 20
sizes.sort(key=lambda s: (abs(s[0]-s[3]) + abs(s[1]-s[2]), s))
C = []
nv = 0

def var():
    global nv
    nv += 1
    return nv

def AND(x, y):
    z = var()
    C.extend(([-z, x], [-z, y], [-x, -y, z]))
    return z

def OR(xs):
    z = var()
    C.append([-z, *xs])
    C.extend([z, -x] for x in xs)
    return z

def thresholds(xs, limit):
    # For upper bounds, only the implication "count >= k implies bit k" is needed.
    old = {}
    for j, x in enumerate(xs, 1):
        new = {}
        for k in range(1, min(j, limit) + 1):
            z = new[k] = var()
            if k in old:
                C.append([-old[k], z])
            C.append([-x, z] if k == 1 else [-x, -old[k-1], z])
        old = new
    return old

B = {e: var() for e in edges}
R = [[var() for _ in range(4)] for i in V]
for row in R:
    C.append(row)
    C.extend([-x, -y] for x, y in combinations(row, 2))
rank_counts = [thresholds([row[r] for row in R], 7) for r in range(4)]
C.extend([-t[7]] for t in rank_counts)
D = [var() for _ in range(n-1)]
desc = thresholds(D, 3)

for i, j in edges:
    x = B[i, j]
    for r, s in product(range(4), repeat=2):
        pair = [-R[i][r], -R[j][s]]
        if r >= s:
            C.append(pair + [-x])
        elif s-r == 2:
            C.append(pair + [x])
        if j == i+1:
            C.append(pair + [D[i] if r > s else -D[i]])
for j in V:
    for r in (1, 2, 3):
        C.append([-R[j][r]] + [AND(B[i, j], R[i][r-1]) for i in range(j)])

# Exact Boolean product for increasing blue paths of two and three edges.
prev = B
for length in (2, 3):
    curr = {}
    for i, j in edges:
        if j-i >= length:
            curr[i, j] = OR([AND(prev[i, k], B[k, j])
                             for k in range(i+length-1, j)])
    prev = curr
for i, j in edges:
    clause = [-R[i][0], -R[j][3], B[i, j]]
    if (i, j) in prev:
        p = prev[i, j]
        C.append([-p, -B[i, j]])
        clause.append(p)
    C.append(clause)
for i, j, k, l in combinations(V, 4):
    C.append([-B[i,j], -B[j,k], -B[k,l], -B[i,l]])

# L and H are red paths that start at the low and high endpoint, respectively.
# Taking the outer red edge leaves a path of the opposite orientation.
L, H = {}, {}
for width in range(1, n):
    for i in range(n-width):
        j = i + width
        for k in range(2, min(7, width+1)+1):
            for A, opposite, low in ((L,H,True), (H,L,False)):
                keep = (i,j-1,k) if low else (i+1,j,k)
                inner = (i+1,j,k-1) if low else (i,j-1,k-1)
                out = []
                if k < 7:
                    z = A[i,j,k] = var()
                    out = [z]
                    if keep in A:
                        C.append([-A[keep], z])
                    if k > 2:
                        C.append([-z, A[i,j,k-1]])
                C.append([B[i,j]] + ([] if k == 2 else [-opposite[inner]]) + out)

# Short-span redundant clauses speed up propagation.
alt = (0,6,1,5,2,4,3)
for t in combinations(V, 7):
    if t[-1]-t[0] <= 9:
        for p in (alt, tuple(6-x for x in alt)):
            C.append([B[tuple(sorted((t[u], t[v])))] for u,v in zip(p,p[1:])])

# Four disjoint half-open spans iff no three cuts hit all blue edges.
# For cuts leaving a block of size >=7 this follows already from red avoidance.
for s in sizes:
    bounds = (0, s[0], sum(s[:2]), sum(s[:3]), n)
    C.append([B[i,j] for lo,hi in zip(bounds,bounds[1:])
              for i,j in combinations(range(lo,hi),2)])

def certify(model, expected_sizes, cap):
    positive = {x for x in model if x > 0}
    blue = {e for e in edges if B[e] in positive}
    def isblue(i,j):
        return (min(i,j),max(i,j)) in blue
    rank = []
    for j in V:
        rank.append(1+max((rank[i] for i in range(j) if isblue(i,j)), default=0))
    assert tuple(rank.count(r) for r in range(1,5)) == expected_sizes
    assert rank == [next(r+1 for r in range(4) if R[i][r] in positive) for i in V]
    assert cap is None or sum(x>y for x,y in zip(rank,rank[1:])) <= cap
    red = [0,0]
    n7 = n4 = blue_cycles = 0
    for t in combinations(V,7):
        n7 += 1
        for d, seq in enumerate((t,t[::-1])):
            red[d] += not any(isblue(seq[u],seq[v]) for u,v in zip(alt,alt[1:]))
    for i,j,k,l in combinations(V,4):
        n4 += 1
        blue_cycles += all(isblue(u,v) for u,v in ((i,j),(j,k),(k,l),(l,i)))
    spans = []
    end = 0
    for i,j in sorted(blue,key=lambda e:(e[1],e[0])):
        if end <= i:
            spans.append((i,j))
            end = j
    assert (n7,n4,red,blue_cycles) == (116280,5985,[0,0],0)
    assert max(rank) == 4 and len(spans) >= 4
    print("CERTIFIED: rank =",rank,"disjoint spans =",spans,flush=True)
    print("blue upper triangle, row i starts at j=i+1:",
          [''.join(str(int(isblue(i,j))) for j in range(i+1,n)) for i in range(n-1)])
    print("direct, reflected, blue cycle:",*red,blue_cycles,"subsets:",n7,n4,flush=True)

print("variables",nv,"clauses",len(C),"size cases",len(sizes),flush=True)
with Solver(name="g4", bootstrap_with=C) as sol:
    for cap, deadline in ((1,70), (2,155), (None,276)):
        result = {"UNSAT":[], "UNKNOWN":[]}
        for h,s in enumerate(sizes):
            remaining = start + deadline - monotonic()
            if remaining <= 0:
                result["UNKNOWN"].extend(sizes[h:])
                break
            assumptions = [-rank_counts[r][s[r]+1] for r in range(4)]
            if cap is not None:
                assumptions.append(-desc[cap+1])
            timer = Timer(remaining/(len(sizes)-h), sol.interrupt)
            timer.start()
            try:
                ans = sol.solve_limited(assumptions=assumptions, expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sol.clear_interrupt()
            if ans is True:
                certify(sol.get_model(), s, cap)
                raise SystemExit
            result["UNSAT" if ans is False else "UNKNOWN"].append(s)
        print("descent cap",cap,result,"conflicts",sol.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
```
