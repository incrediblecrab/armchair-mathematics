```python
from functools import cache
from math import isqrt
from collections import Counter, defaultdict
from time import monotonic
import signal

B = 1 << 48
start = monotonic()

@cache
def inv(d):
    k = isqrt(B*B // d)
    return k, k + (k*k*d != B*B)

@cache
def q(d, j):
    if d == j:
        return 0, 0
    x, y = inv(d)
    u, v = inv(j)
    lo = max(0, x-v, u-y)
    hi = max(y-u, v-x)
    return lo*lo//B, (hi*hi+B-1)//B

def layer(lo, hi):
    cap = 2*hi
    a = [0]*3 + [q(d, 2)[1] for d in range(3, cap+1)]
    b = [0]*3 + [q(d, 1)[1] for d in range(3, cap+1)]
    bonus = [0]*3 + [b[d]-q(d, 2)[0] for d in range(3, cap+1)]
    calls, unresolved = Counter(), Counter()
    samples = defaultdict(list)

    def test(ds, s, p, base):
        m, h, D = (s+p)//2, len(ds), ds[0]
        if p > s-2*(h-1):
            return
        L0 = max(p, D)
        if base + p*bonus[D] <= (L0-2)*B:
            return

        # Disjoint stars form a forest. Selecting a branch center forbids
        # at most 1+D^2 branch centers within distance two.
        L0 = max(L0, 2 + sum(d-2 for d in ds[::1+D*D]))
        if base + p*bonus[D] <= (L0-2)*B:
            return

        # Bound every assignment of the p pendant threads simultaneously.
        # For a pendant with a subdivision, q(d,2)+q(2,1) <= q(d,1).
        # The bonus for assigning a pendant rather than an internal incidence
        # is increasing in d. Across connected branch sets of order >1,
        # each branch needs at least one nonpendant incidence.
        f = ds[-1]
        rem = []
        left, pendQ = p, 0
        for d in ds:
            take = min(left, d-(h > 1))
            left -= take
            pendQ += take*b[d]
            rem.append((d, d-take))
        if left:
            return
        allQ = pendQ + sum(k*a[d] for d, k in rem)
        if allQ <= (L0-2)*B:
            return
        calls[m] += 1

        # L is the actual maximum spanning-tree leaf count in the shortest
        # realization of a single-edge mask. Test only integers permitting
        # the strict inequality Q>L-2.
        for L in range(L0, 3+(allQ-1)//B):
            # For stars at u,v delete at most
            # max(0, |N(u) intersect N(v)| + [u~v] - 1) edges at v to
            # keep their union acyclic. A spanning tree extending that
            # forest has >= deg_T(u)+deg_T(v)-2 leaves.
            # Sum the necessary common neighbors/direct contacts at a
            # maximum-degree pivot; its neighbors have total degree at
            # most the D largest other degrees (pad with twos).
            demand = sum(d+D-1-L for d in ds[1:] if d+D-2 > L)
            supply = sum(ds[1:D+1]) + 2*max(0, D-(h-1))
            if demand > supply:
                continue

            # Lift any spanning tree of the h branch vertices. Each
            # non-tree, nonsingle branch thread gives at least one new
            # leaf, including a returning thread. Hence their total
            # number, including the tree threads that are nonsingle,
            # is at most h-1+L-p.
            slots = min(s-p, 2*(h-1+L-p))
            U = pendQ
            for d, k in rem:
                t = min(slots, k)
                slots -= t
                # A direct edge between branch degrees d,e has defect
                # <= q(d,f)+q(e,f), since f is the minimum branch degree.
                U += t*a[d] + (k-t)*q(d, f)[1]
            # Assigning endpoints in descending d to pendant, then
            # subdivided, then direct slots maximizes the exact upper
            # bound: q(d,i)-q(d,j) increases in d for i<j<=d.
            if U <= (L-2)*B:
                continue
            unresolved[m] += 1
            if len(samples[m]) < 8:
                samples[m].append((tuple(ds), p, L, (U-(L-2)*B)*10**6//B))
            break

    for s in range(lo, cap+1):
        pmin, pmax = max(0, 2*lo-s), min(s, cap-s)
        if pmin > pmax:
            continue
        for D in range(3, s+1):
            peak = max(pmin, min(D, pmax))
            cutoff = (max(peak,D)-2)*B - peak*bonus[D]
            # With branch degree sum s, the leaf-count test is hardest
            # at p=D in the piecewise-linear coarse bound (clamp to range).
            if s*a[D] <= cutoff:
                continue
            ds = [D]
            def visit(left, top, base):
                if left == 0:
                    if base > cutoff:
                        for p in range(pmin+(pmin-s)%2, pmax+1, 2):
                            test(ds, s, p, base)
                    return
                top = min(left, top)
                if top < 3 or base+left*a[top] <= cutoff:
                    return
                for d in range(top, 2, -1):
                    if base+left*a[d] <= cutoff:
                        break
                    if left-d in (1, 2):
                        continue
                    ds.append(d)
                    visit(left-d, d, base+d*a[d])
                    ds.pop()
            visit(s-D, D, D*a[D])
    return calls, unresolved, samples

def timeout(*_):
    raise TimeoutError

signal.signal(signal.SIGALRM, timeout)
signal.alarm(265)
last = 13
try:
    for lo, hi in [(14,20),(21,26),(27,32),(33,38),(39,44),(45,50),
                   (51,56),(57,62),(63,68),(69,74),(75,80),(81,86)]:
        calls, holes, examples = layer(lo, hi)
        print("layers", (lo,hi), "degree profiles needing mask-aware bound",
              sorted(calls.items()), "unresolved", sorted(holes.items()),
              "elapsed", round(monotonic()-start,2), flush=True)
        if holes:
            first = min(holes)
            last = first-1
            print("First unresolved: (descending branch degrees, pendant count,"
                  " candidate leaf count, upper excess in millionths)",
                  examples[first], flush=True)
            break
        last = hi
except TimeoutError:
    print("Interrupted batch not counted.", flush=True)
finally:
    signal.alarm(0)
    print("Every core and every mask certified through", last,
          "core edges; no matrix enumeration necessary inside a certified profile.",
          flush=True)
```
