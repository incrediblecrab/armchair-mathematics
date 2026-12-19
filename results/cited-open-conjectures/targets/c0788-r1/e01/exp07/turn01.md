```python
from itertools import combinations
from math import comb, gcd
from time import monotonic
import numpy as np

# Six full fibers, with one point deleted. Translate the deleted point to (0,0).
# This also tests the undeleted six-fiber sets, by inclusion.
def full_packet_search(n, deadline):
    m = n // 3
    assert n == 3*m and m % 2 == 1
    cells = set(range(1, 3*n))  # cell r*n+h represents horizontal residue r, height h
    units = [d for d in range(1, n) if gcd(d, n) == 1]
    orbits = []
    while cells:
        root = min(cells)
        orb, stack = {root}, [root]
        while stack:
            r, h = divmod(stack.pop(), n)
            images = [((-r) % 3, h), ((r+h) % 3, h), (r, (h+m*r) % n)]
            images.extend((r, d*h % n) for d in units)
            for s, z in images:
                p = s*n+z
                if p not in orb:
                    orb.add(p)
                    stack.append(p)
        cells -= orb
        orbits.append(sorted(orb))
    orbits.sort(key=lambda o: (-len(o), o[0]))

    # Bit (t*3+r)*n+h records length t and quotient sum (r,h).
    block = 3*n
    cap = (1 << ((n+1)*block))-1
    rep_h = cap // ((1 << n)-1)
    rep_r = cap // ((1 << block)-1)
    trans, midmask, endmask, tag = {}, {}, {}, {}
    for p in range(1, 3*n):
        r, h = divmod(p, n)
        tag[p] = (r, h % 3)
        close = []
        for j in range(1, m+1):
            y, x = j*h % n, (j*r % 3)*n
            trans[p, j] = (y, ((1 << (n-y))-1)*rep_h,
                           x, ((1 << (block-x))-1)*rep_r, j*block)
            close.append(1 << ((n-j)*block+((-j*r) % 3)*n+(-j*h) % n))
        midmask[p], endmask[p] = sum(close[:-1]), close[-1]

    def shift(v, op):
        y, ym, x, xm, off = op
        if y:
            lo = v & ym
            v = (lo << y) | ((v ^ lo) >> (n-y))
        if x:
            lo = v & xm
            v = (lo << x) | ((v ^ lo) >> (block-x))
        return (v << off) & cap

    def append(a, w, p):
        mid = 0
        for j in range(1, m):
            mid |= shift(a, trans[p, j])
        return (a | mid | shift(a, trans[p, m]),
                w | mid | shift(w, trans[p, m]))

    # 'wide' means at least one full fiber was used partially; then
    # j*(m-j) >= m-1. Otherwise a length-n profile is three whole fibers.
    def reason(a, w, p, pairs):
        if tag[p] in pairs:
            return 1
        if (a & midmask[p]) or (w & endmask[p]):
            return 2
        return 0

    def nextpairs(pairs, prefix, p):
        r, h = tag[p]
        return pairs | {(( -r-tag[q][0]) % 3, (-h-tag[q][1]) % 3) for q in prefix}

    def actual(prefix):
        pts = [(3*j, 0) for j in range(1, m)]
        for p in prefix:
            r, h = divmod(p, n)
            pts.extend((r+3*j, h) for j in range(m))
        assert len(set(pts)) == len(pts)
        dp = np.zeros((n+1, n, n), dtype=object)
        dp[0, 0, 0] = 1
        for x, y in pts:
            dp[1:] += np.roll(dp[:-1], (x, y), axis=(1, 2))
        return int(dp[n, 0, 0])

    init = sum(1 << (j*block) for j in range(m))
    # Independent checks against the definition, including prefixes too small
    # or too structured to fill all quotient sums.
    rng = np.random.default_rng(n)
    for sz in (2, 3, 3, 4, 5):
        seq = list(map(int, rng.choice(np.arange(1, 3*n), sz, replace=False)))
        a, w, pairs, prefix = init, 0, set(), []
        found = False
        for p in seq:
            found |= bool(reason(a, w, p, pairs))
            a, w = append(a, w, p)
            pairs = nextpairs(pairs, prefix, p)
            prefix.append(p)
        assert found == (actual(prefix) > 0)

    covered = [0, 0, 0]
    calls = 0
    candidate = None
    def dfs(rest, start, prefix, a, w, pairs):
        nonlocal calls, candidate
        left = 5-len(prefix)
        for i in range(start, len(rest)-left+1):
            p = rest[i]
            calls += 1
            if calls % 8192 == 0 and monotonic() > deadline:
                raise TimeoutError
            why = reason(a, w, p, pairs)
            if why:
                covered[why] += comb(len(rest)-i-1, left-1)
            elif left == 1:
                result = actual(prefix+[p])
                assert result == 0
                candidate = (prefix+[p], result)
                return
            else:
                aa, ww = append(a, w, p)
                dfs(rest, i+1, prefix+[p], aa, ww, nextpairs(pairs, prefix, p))
                if candidate is not None:
                    return

    # Pin a representative from the first occupied orbit; do not constrain
    # which other points of that orbit may occur.
    expected = 0
    try:
        for i, orb in enumerate(orbits):
            p = orb[0]
            rest = orb[1:] + [q for later in orbits[i+1:] for q in later]
            if len(rest) < 4:
                continue
            expected += comb(len(rest), 4)
            a, w = append(init, 0, p)
            dfs(rest, 0, [p], a, w, set())
            if candidate is not None:
                print("CANDIDATE", n, "punctured (0,0), full (r,h):",
                      [divmod(q, n) for q in candidate[0]], "exact count", candidate[1])
                return False
    except TimeoutError:
        print("partial n", n, "anchor cases rejected", sum(covered), "prefix tests", calls)
        return False
    assert sum(covered) == expected
    print("complete n", n, "normalized five-full choices", comb(3*n-1, 5),
          "anchor cases", expected, "whole-triple / wide rejections", covered[1:],
          "survivors 0", flush=True)
    return True

deadline = monotonic()+220
for n in (9, 15, 21, 27, 33, 39, 45):
    if monotonic() > deadline or not full_packet_search(n, deadline):
        break
```
