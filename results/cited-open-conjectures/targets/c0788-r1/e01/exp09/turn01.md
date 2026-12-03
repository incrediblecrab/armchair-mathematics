```python
from itertools import product
from math import comb

# Normalize the common sum to z=(1,0). Test three reflected length-L
# progressions, first exhausting parallel cosets of an order-L subgroup.
# Both orientations matter: z can be parallel or transverse modulo 2.
def signed_interval(L, s):
    q, r = divmod(L + s, 2)
    lo = q*(q-1) + r*q - L*(L-1)//2
    return lo, s*(L-1) - lo

# Check the interval formula independently, including its parity-sensitive ends.
for L in range(2, 9):
    actual = {s: set() for s in range(-L, L+1)}
    for a in product((-1, 0, 1), repeat=L):
        actual[sum(a)].add(sum(j*c for j, c in enumerate(a)))
    for s, ts in actual.items():
        lo, hi = signed_interval(L, s)
        assert ts == set(range(lo, hi+1))

def search(n, vertical):
    L, width = n//3, 2*n
    vx, vy = (0, 3) if vertical else (3, 0)
    mx, my = (n, 3) if vertical else (3, n)
    N = width*n
    full = (1 << N)-1
    rowones = full // ((1 << width)-1)
    left = [rowones * ((1 << (width-d))-1) for d in range(width)]

    def shift(b, x, y):
        if x:
            m = left[x]
            b = ((b & m) << x) | ((b & (full ^ m)) >> (width-x))
        k = width*y
        return (((b << k) & full) | (b >> (N-k))) if k else b

    def add(b, pts):
        out = 0
        for x, y in pts:
            out |= shift(b, x, y)
            if out == full:
                break
        return out

    classes = []
    for x, y in product(range(mx), range(my)):
        mate = ((1-x) % mx, -y % my)
        if (x,y) >= mate:
            continue
        P = {((x+j*vx) % n, (y+j*vy) % n) for j in range(L)}
        core = P | {((1-a) % n, -b % n) for a,b in P}
        assert len(core) == 2*L
        # A profile contributes (2*s*x - s + 2*t*vx, s*y + t*vy)
        # in C_(2n) x C_n. Its first-coordinate parity records s mod 2.
        pts = set()
        for s in range(-L, L+1):
            lo, hi = signed_interval(L, s)
            for t in range(lo, min(hi+1, lo+L)):
                pts.add(((s*(2*x-1)+2*t*vx) % width, (s*y+t*vy) % n))
        mask = sum(1 << (b*width+a) for a,b in pts)
        # Profiles are closed under negation, so this is target minus support.
        classes.append(((x,y), core, tuple(pts), mask, shift(mask,n,0)))

    bases = survivors = extensions = misses = 0
    first = None
    for i in range(len(classes)-2):
        for j in range(i+1, len(classes)-1):
            ab = add(classes[i][3], classes[j][2])
            for k in range(j+1, len(classes)):
                bases += 1
                if ab & classes[k][4]:  # e=0 target is (-n,0)=(n,0)
                    continue
                survivors += 1
                support = add(ab, classes[k][2])
                inds = (i,j,k)
                core = set.union(*(classes[h][1] for h in inds))
                assert len(core) == 2*n
                missing = []
                for x,y in product(range(n), repeat=2):
                    if (x,y) in core:
                        continue
                    extensions += 1
                    target = ((1-n-2*x) % width) + width*((-y) % n)
                    if not ((support >> target) & 1):
                        missing.append((x,y))
                misses += len(missing)
                if first is None:
                    first = ([classes[h][0] for h in inds], len(missing))
                if missing:
                    # Independent certificate directly from distinct points,
                    # with no use of pair symmetry or progression profiles.
                    w = missing[0]
                    A = sorted(core | {w})
                    dp = [dict() for _ in range(n+1)]
                    dp[0][(0,0)] = 1
                    for idx,(x,y) in enumerate(A):
                        for h in range(min(n,idx+1),0,-1):
                            for (a,b),c in dp[h-1].items():
                                q = ((a+x)%n,(b+y)%n)
                                dp[h][q] = dp[h].get(q,0)+c
                    assert sum(dp[n].values()) == comb(2*n+1,n)
                    assert dp[n].get((0,0),0) == 0
                    print("COUNTEREXAMPLE", n, "A", A, "w", w,
                          "zero_count", 0, "distinct_n_sums", len(dp[n]), flush=True)
                    return True
    assert bases == comb(len(classes),3)
    print("n", n, "v", (vx,vy), "cores", bases, "e0_free", survivors,
          "outside_tested", extensions, "uncovered", misses,
          "first_e0_free_(starts,uncovered)", first, flush=True)
    return False

for n in (6,12,18,24,30,36):
    if any(search(n, vertical) for vertical in (False, True)):
        break
```
