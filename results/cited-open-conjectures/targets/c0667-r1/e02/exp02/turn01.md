```python
from functools import cache
from collections import Counter

BITS = 48
S = 1 << BITS

# (c_0,...,c_m) represents sum_j c_j x^(order-2j).
def mul(a, b):
    if len(a) == 1:
        return b  # all characteristic polynomials here are monic
    if len(b) == 1:
        return a
    z = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z[i + j] += u * v
    return tuple(z)

def sub_shift(a, b, weight):
    z = list(a) + [0] * max(0, len(b) + 1 - len(a))
    for j, v in enumerate(b, 1):
        z[j] -= weight * v
    while z[-1] == 0:
        z.pop()
    return tuple(z)

# Rooted isomorphism types are multisets of smaller rooted types.
kids = [()]
index = {(): 0}
P, D = [(1,)], [(1,)]
end = [0, 1]  # IDs below end[h] have order at most h

def multisets(left, first=0):
    if left == 0:
        yield ()
        return
    for v in range(first, end[left]):
        for rest in multisets(left - size[v], v):
            yield (v,) + rest

size = [1]
for h in range(2, 15):
    for c in multisets(h - 1):
        u, v = index[c[:-1]], c[-1]
        index[c] = len(kids)
        kids.append(c)
        size.append(h)
        # Add the edge from the old root to the root of child v.
        P.append(sub_shift(mul(P[u], P[v]), mul(D[u], D[v]), 1))
        D.append(mul(D[u], P[v]))
    end.append(len(kids))

assert [end[h] - end[h-1] for h in range(10, 15)] == [
    719, 1842, 4766, 12486, 32973
]

@cache
def radius_bin(c):
    # After removing zero roots the polynomial is q(x^2).
    # At Y=t^2, test all Taylor coefficients of S^(2 deg q) q(Y/S^2).
    # They are all nonnegative iff Y is at or above its largest root:
    # above it use the real linear factors; below it a positive shift
    # reaches a zero, impossible for a nonnegative Taylor expansion.
    a = tuple(v << (2 * BITS * j) for j, v in enumerate(c))
    derivatives = []
    while len(a) > 1:
        derivatives.append((a[0], a[1:]))
        m = len(a) - 1
        a = tuple((m-j) * a[j] for j in range(m))

    def above(t):
        y = t*t
        for lead, tail in derivatives:
            v = lead
            for b in tail:
                v = v*y + b
            if v < 0:
                return False
        return True

    lo, hi = 0, 8*S  # even the full doubled tree has rho^2 <= 28
    assert not above(lo) and above(hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if above(mid):
            hi = mid
        else:
            lo = mid
    return lo, hi

@cache
def shape(i):
    return "(" + "".join(shape(v) for v in kids[i]) + ")"

def broom(h, k):
    i = index[(0,) * k]
    for _ in range(h-k-1):
        i = index[(i,)]
    return i

print("All interval endpoints are integers in units of 1/", S, sep="")
for h in range(10, 15):
    ids = range(end[h-1], end[h])
    Q, gap = {}, {}
    for i in ids:
        # Antisymmetric factor P; symmetric factor Q=xP-2D.
        Q[i] = sub_shift(P[i], D[i], 2)
        rlo, rhi = radius_bin(P[i])
        Rlo, Rhi = radius_bin(Q[i])
        gap[i] = (Rlo-rhi, Rhi-rlo)

    comets = [broom(h, k) for k in range(h)]
    comet_set = set(comets)
    best = min(comets, key=lambda i: gap[i][1])

    def compare(i):
        if gap[i][0] > gap[best][1]:
            return "strict_loss"
        if gap[i][1] < gap[best][0]:
            return "strict_win"
        if (P[i], Q[i]) == (P[best], Q[best]):
            return "exact_tie"
        return "unresolved"

    counts = Counter(compare(i) for i in ids)
    print("\nn =", 2*h+1, "rooted types =", len(ids), "comparisons =", dict(counts))
    print("best comet k =", [k for k,i in enumerate(comets) if compare(i) == "exact_tie"],
          "unresolved comet k =", [k for k,i in enumerate(comets) if compare(i) == "unresolved"])

    def certificate(label, i):
        print(label, "rooted parentheses =", shape(i), "P =", P[i], "D =", D[i],
              "r =", radius_bin(P[i]), "R =", radius_bin(Q[i]), "gap =", gap[i])

    certificate("best comet", best)
    others = [i for i in ids if i not in comet_set]
    upper = min(gap[i][1] for i in others)
    lower = min(gap[i][0] for i in others)
    nearest = [i for i in others if gap[i][0] <= upper]
    print("nearest noncomet count =", len(nearest),
          "1024 * (minimum noncomet gap / best comet gap) enclosed by",
          (1024*lower // gap[best][1], -((-1024*upper) // gap[best][0])))
    for i in nearest[:3]:
        certificate("nearest noncomet", i)
    print(flush=True)
```
