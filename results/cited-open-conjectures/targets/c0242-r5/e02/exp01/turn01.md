```python
from math import comb, gcd
from time import monotonic

# Column order: extension coordinate first, then parent moments in increasing order.
def columns(n, r):
    N = n - 1
    a, prev = 1, 0
    V = []
    for k in range(n):
        sign = (-1) ** (k & 1)
        V.append((sign * (a + prev),) +
                 tuple(sign * a * k**j for j in range(r - 1)))
        prev, a = a, a * (N - k) // (k + 1)
    return V

def reduce_col(x, B, start=0):
    x = list(x)
    for i in range(start, len(B)):
        p = B[i]
        if p is not None and x[i]:
            q = x[i] // p[i]
            if q:
                for j in range(i, len(B)):
                    x[j] -= q * p[j]
    return tuple(x)

# Lower-triangular column HNF, with absent pivots represented by None.
def insert(B, x):
    x = reduce_col(x, B)
    if not any(x):
        return B
    B = list(B)
    for i, b in enumerate(x):
        # x can change after a pivot operation.
        b = x[i]
        if not b:
            continue
        p = B[i]
        if p is None:
            B[i] = x if b > 0 else tuple(-t for t in x)
            break
        a = p[i]
        g = gcd(a, b)
        if g == a:
            x = tuple(t - (b // a) * h for t, h in zip(x, p))
        else:
            v = pow(b // g, -1, a // g)
            u = (g - v * b) // a
            B[i] = tuple(u*h + v*t for h, t in zip(p, x))
            x = tuple((a//g)*t - (b//g)*h for h, t in zip(p, x))
    for i in reversed(range(len(B))):
        if B[i] is not None:
            B[i] = reduce_col(B[i], B, i + 1)
    return tuple(B)

def precompute(V):
    n, r = len(V), len(V[0])
    L = (n + 1) // 2
    H = [None] * (L + 1)
    B = (None,) * r
    D = (0,) * r
    g = 0
    H[L] = (g, B, D)
    for i in reversed(range(L)):
        h = n - 1 - i
        pair = (V[i],) if i == h else (V[i], V[h])
        D = tuple(gcd(d, *(v[j] for v in pair)) for j, d in enumerate(D))
        newg = gcd(*D)
        if g and g != newg:
            f = g // newg
            B = tuple(None if p is None else tuple(f*x for x in p) for p in B)
        g = newg
        for v in pair:
            B = insert(B, tuple(x // g for x in v))
        H[i] = (g, B, D)
    return H

def inside(s, g, B):
    if not any(s):
        return True
    if not g or any(x % g for x in s):
        return False
    return not any(reduce_col(tuple(x // g for x in s), B))

def certificate(n, r, mask):
    K = [k for k in range(n) if (mask >> k) & 1]
    assert K
    terms = [(k, (-1)**(k & 1) * comb(n, k)) for k in K]
    moments = tuple(sum(w * k**j for k, w in terms) for j in range(r))
    assert moments == (0,) * r
    print("CERTIFICATE child_n", n, "selected_weights", K,
          "last_bit", 0, "child_moments", moments, flush=True)

def search(n, r=4, cap=16000, seconds=38, control=False):
    start = monotonic()
    V = columns(n, r)
    H = precompute(V)
    prep = monotonic() - start
    L = len(H) - 1
    zero = (0,) * r
    # Value: preferred witness (nonempty if one exists), total multiplicity.
    cur = {zero: (0, 1)}
    lo = [sum(min(0, v[j]) for v in V) for j in range(r)]
    hi = [sum(max(0, v[j]) for v in V) for j in range(r)]
    peak = 1
    tried = bound_rej = lattice_rej = joint_only = merges = 0

    def summary(status, depth, width):
        print("n", n, "r", r, status, "complete_layers", depth, "of", L,
              "last_complete_width", width, "peak_complete_width", peak,
              "tried", tried, "bounds_rej", bound_rej, "lattice_rej", lattice_rej,
              "of_which_passed_all_coordinate_gcds", joint_only, "merged", merges,
              "prep_sec", round(prep, 2), "total_sec", round(monotonic()-start, 2),
              flush=True)

    for i in range(L):
        h = n - 1 - i
        pair = (V[i],) if h == i else (V[i], V[h])
        for v in pair:
            for j, x in enumerate(v):
                lo[j] -= min(0, x)
                hi[j] -= max(0, x)
        choices = [(zero, 0), (V[i], 1 << i)]
        if h != i:
            choices += [(V[h], 1 << h),
                        (tuple(x+y for x, y in zip(V[i], V[h])), (1 << i) | (1 << h))]
        g, B, D = H[i+1]
        nxt = {}
        for idx, (s, (w, c)) in enumerate(cur.items()):
            if not (idx & 255) and monotonic() - start > seconds:
                summary("TIME_CUTOFF", i, len(cur))
                return None
            for v, bits in choices:
                tried += 1
                t = s if not bits else tuple(a+b for a, b in zip(s, v))
                if any(not (-hi[j] <= x <= -lo[j]) for j, x in enumerate(t)):
                    bound_rej += 1
                    continue
                if not inside(t, g, B):
                    lattice_rej += 1
                    if all((x % d == 0) if d else (x == 0) for x, d in zip(t, D)):
                        joint_only += 1
                    continue
                mask = w | bits
                if mask and t == zero and not control:
                    certificate(n, r, mask)
                    summary("HIT_WITH_ZERO_COMPLETION", i, len(cur))
                    return "hit"
                old = nxt.get(t)
                if old is not None:
                    merges += 1
                    nxt[t] = (old[0] or mask, old[1] + c)
                else:
                    nxt[t] = (mask, c)
                    if len(nxt) > cap:
                        summary("WIDTH_CUTOFF", i, len(cur))
                        print("incomplete_next_width_at_least", len(nxt), flush=True)
                        return None
        cur = nxt
        peak = max(peak, len(cur))
    assert set(cur) == {zero}
    w, c = cur[zero]
    assert bool(w) == (c > 1)
    if not control or c > 1:
        summary("EXHAUSTED", L, len(cur))
        print("nonempty_normalized_profiles", c-1, flush=True)
        if w:
            certificate(n, r, w)
    return c-1

# Independent exhaustive oracle: each of the r consecutive differences of
# order n-r+1 must vanish. Gray coding visits all 2^n profiles with F(n)=0.
def brute(n, r):
    m = n-r+1
    v = [tuple((-1)**((k-a) & 1)*comb(m, k-a) if 0 <= k-a <= m else 0
               for a in range(r)) for k in range(n)]
    s = [0]*r
    count = 0
    for i in range(1, 1 << n):
        k = (i & -i).bit_length()-1
        e = -1 if i & (2 << k) else 1
        for a in range(r):
            s[a] += e*v[k][a]
        count += not any(s)
    return count

controls = [(n, 4) for n in range(4, 17)] + [(14, 2), (15, 3)]
for n, r in controls:
    got, expected = search(n, r, control=True), brute(n, r)
    assert got == expected, (n, r, got, expected)
    print("oracle_match", n, r, expected, flush=True)

deadline = monotonic() + 235
for n in range(8193, 8205):
    remaining = deadline - monotonic()
    if remaining < 12:
        print("batch_budget: first_unattempted_n", n, flush=True)
        break
    if search(n, seconds=min(38, remaining)) == "hit":
        break
```
