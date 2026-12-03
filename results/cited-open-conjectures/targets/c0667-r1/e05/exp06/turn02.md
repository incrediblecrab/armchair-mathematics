```python
from math import prod

# A parent list specifies the tree: vertex i>0 is adjacent to par[i].
def path(edges):
    return [-1] + list(range(edges))

def arm(par, hub, length):
    for _ in range(length):
        par.append(hub)
        hub = len(par) - 1

def decorate(par, hub):
    for length in (1, 1, 1, 1, 1, 2, 2):
        arm(par, hub, length)

def two_heads(hub_distance):
    par = path(hub_distance)
    for hub in (0, hub_distance):
        decorate(par, hub)
    return par

H = path(7)
decorate(H, 0)
stretch = two_heads(7 + 4 + 7)
pad_path = two_heads(7 + 2 + 7)
arm(pad_path, 8, 2)
pad_leaves = two_heads(7 + 2 + 7)
arm(pad_leaves, 8, 1)
arm(pad_leaves, 8, 1)

def comet(n, k):
    d = n - 2*k - 1
    par = path(d)
    for hub in (0, d):
        for _ in range(k):
            arm(par, hub, 1)
    return par

# Exact inertia, without symbolic real-root isolation. Every probe m/Q
# is nonintegral, so no subtree adjacency polynomial (monic over Z) vanishes.
Q = 1 << 100
def isolate(par, ranks):
    n = len(par)
    children = [[] for _ in par]
    for v in range(1, n):
        children[par[v]].append(v)

    def above(i):
        m = 2*i + 1
        F, D = [0]*n, [0]*n
        count = 0
        for v in reversed(range(n)):
            ch = children[v]
            D[v] = prod(F[u] for u in ch)
            F[v] = m*D[v] - Q*Q*sum(D[u]*(D[v]//F[u]) for u in ch)
            # F[v]/D[v] is the leaf-elimination pivot of mI-QA.
            count += (F[v] < 0) != (D[v] < 0)
        return count

    result = []
    for rank in ranks:
        lo, hi = 0, n*Q//2
        assert above(lo) >= rank > above(hi)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= rank:
                lo = mid
            else:
                hi = mid
        result.append((2*lo+1, 2*hi+1))
    return result

def gap(roots):
    (a,b), (c,d) = roots
    return a-d, b-c

def scaled(I, scale=1 << 72):
    return I[0]*scale//Q, -((-I[1]*scale)//Q)

def ratio(A, B, scale=10**6):
    assert min(A[0], B[0]) > 0
    return A[0]*scale//B[1], -((-A[1]*scale)//B[0])

n = 37
comets = {k: comet(n,k) for k in range((n-2)//2+1)}
trees = {**comets, "stretch": stretch, "pad_path": pad_path, "pad_leaves": pad_leaves}
assert len(H) == 17 and all(len(t) == n for t in trees.values())
roots = {k: isolate(t, (1,2)) for k,t in trees.items()}
gaps = {k: gap(ab) for k,ab in roots.items()}
rank = sorted(comets, key=lambda k: gaps[k][0])
winner = rank[0]
assert all(gaps[winner][1] < gaps[k][0] for k in rank[1:])
r, = isolate(H, (1,))
assert r[0] > 2*Q

print("n, number of comets, winning k, runner-up k:", n, len(rank), *rank[:2])
print("rho(H) * 2^72:", scaled(r))
for k in [*rank[:2], "stretch", "pad_path", "pad_leaves"]:
    print(k, "lambda1, lambda2, gap (all * 2^72):",
          *(scaled(ab) for ab in roots[k]), scaled(gaps[k]),
          "gap/G37 * 10^6:", ratio(gaps[k], gaps[winner]))
print("stretch lambda2 > rho(H):", roots["stretch"][1][0] > r[1])
print("stretch lambda1 < padded-path lambda1:", roots["stretch"][0][1] < roots["pad_path"][0][0])
print("strict gap ordering stretch < padded path < two leaves:",
      gaps["stretch"][1] < gaps["pad_path"][0] and gaps["pad_path"][1] < gaps["pad_leaves"][0])
```
