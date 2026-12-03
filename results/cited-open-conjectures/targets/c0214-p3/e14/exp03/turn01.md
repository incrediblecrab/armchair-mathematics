```python
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, factorial, lcm

def diagram(p):
    return {(i, j) for i, a in enumerate(p) for j in range(i, i + a)}

def grid(cells):
    index = {x: i for i, x in enumerate(cells)}
    return [sum(1 << index[y] for y in ((r-1, c), (r, c-1)) if y in index)
            for r, c in cells]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def successors(pred):
    succ = [0] * len(pred)
    for i, p in enumerate(pred):
        for j in bits(p):
            succ[j] |= 1 << i
    return succ

def connected(s, adj):
    frontier = s & -s
    seen = frontier
    while frontier:
        neighbors = 0
        for i in bits(frontier):
            neighbors |= adj[i]
        frontier = neighbors & s & ~seen
        seen |= frontier
    return seen == s

def eligible(cells):
    pred = grid(cells)
    succ = successors(pred)
    if not connected((1 << len(cells)) - 1, [p | q for p, q in zip(pred, succ)]):
        return False
    lengths = []
    maximal = 0
    for i, p in enumerate(pred):
        v = 0
        for j in bits(p):
            v |= lengths[j]
        lengths.append(v << 1 if p else 1)
        if not succ[i]:
            maximal |= lengths[-1]
    return maximal.bit_count() > 1

def words(w, word="", h=0, peak=0):
    if len(word) == w:
        if h >= 2 and peak == 4:
            yield word
        return
    for step, k in (("+", h+1), ("-", h-1)):
        if 1 <= k <= 4:
            yield from words(w, word + step, k, max(peak, k))

def interval_size(word):
    counts = {0: 1}
    lo = hi = 0
    for step in word:
        lo += step == "-"
        hi += step == "+"
        counts = {k: counts.get(k, 0) + counts.get(k-1, 0)
                  for k in range(lo, hi+1)}
    return sum(counts.values())

def shortlist(w):
    result = []
    walked = 0
    for word in words(w):
        walked += 1
        lam = tuple(w-i for i, a in enumerate(word) if a == "+")
        mu = tuple(w-i for i, a in enumerate(word) if a == "-")
        A, B = diagram(lam), diagram(mu)
        assert B <= A
        cells = sorted(A-B)
        if eligible(cells):
            result.append((interval_size(word), word, lam, mu, cells))
    result.sort(key=lambda x: (x[0], x[1]))  # '+' before '-'
    print("width, walks, connected nonpure:", w, walked, len(result), flush=True)
    return result[:6]

def row_fillings(cells, t):
    rows = {}
    for r, c in cells:
        rows.setdefault(r, []).append(c)
    lastcols, last = [], {(): 1}
    for r, cols in sorted(rows.items()):
        overlap = [(i, lastcols.index(c)) for i, c in enumerate(cols) if c in lastcols]
        new = {}
        for v in combinations_with_replacement(range(t), len(cols)):
            new[v] = sum(count for u, count in last.items()
                         if all(u[j] <= v[i] for i, j in overlap))
        lastcols, last = cols, new
    return sum(last.values())

def sweep(pred, reflection):
    n = len(pred)
    full = (1 << n) - 1
    succ = successors(pred)
    adj = [a | b for a, b in zip(pred, succ)]
    masks = [0]
    for i, p in enumerate(pred):
        masks += [s | (1 << i) for s in masks if s & p == p]
    index = {s: k for k, s in enumerate(masks)}
    N = len(masks)
    top = index[full]

    # Every inclusion has exactly one path adding its cells in label order.
    edges = [[] for _ in pred]
    for k, s in enumerate(masks):
        for i in bits(s):
            if not (s & succ[i]):
                edges[i].append((index[s ^ (1 << i)], k))

    def advance(v):
        z = v.copy()
        for group in edges:
            for a, b in group:
                z[b] += z[a]
        return [x-y for x, y in zip(z, v)]  # proper inclusions only

    D = lcm(*range(1, n+1))
    H = 1 << (2*n-1)
    v = [0] * N
    v[0] = 1
    halves = [0] * N
    halves[0] = H
    slopes = [0] * N
    C = [0]
    for j in range(1, n+1):
        v = advance(v)
        C.append(v[top])
        sign = (-1)**(j-1)
        h = (sign * (comb(2*j-2, j-1)//j)) << (2*(n-j))
        d = sign * (D//j)
        for k, x in enumerate(v):
            if x:
                halves[k] += h*x
                slopes[k] += d*x
    assert C[1] == 1 and C[2] == N-2 and C[-1] > 0

    reflected = [0] * N
    for k, s in enumerate(masks[1:], 1):
        i = s.bit_length()-1
        reflected[k] = reflected[index[s ^ (1 << i)]] | (1 << reflection[i])
    dual = [index[full ^ a] for a in reflected]
    assert all(dual[dual[k]] == k for k in range(N))
    cutnum = sum(halves[k]*halves[dual[k]] for k in range(N) if k not in (0, top))
    assert cutnum + 2*H*halves[top] == H*H

    con = [k for k in range(1, N) if connected(masks[k], adj)]
    assert sum(slopes[k] != 0 for k in con) == sum(x != 0 for x in slopes)
    least = min(con, key=slopes.__getitem__)

    # Convert the endpoint chain vector using signed falling factorials.
    F = factorial(n)
    poly, falling = [0]*(n+1), [1]
    for j in range(1, n+1):
        old = falling
        falling = [0] + old
        for q, x in enumerate(old):
            falling[q] -= (j-1)*x
        weight = C[j]*(F//factorial(j))
        for q, x in enumerate(falling):
            poly[q] += weight*x
    assert sum(poly) == F and poly[1]*D == F*slopes[top]
    assert H*sum(x << (n-q) for q, x in enumerate(poly)) == (F << n)*halves[top]

    if slopes[least] < 0:
        v = [int(k == 0) for k in range(N)]
        certificate = [v[least]]
        for j in range(masks[least].bit_count()):
            v = advance(v)
            certificate.append(v[least])
        print("NEGATIVE SLOPE: ideal mask, proper-chain vector:", masks[least], certificate)
    negatives = [(q, Fraction(x, F)) for q, x in enumerate(poly) if x < 0]
    if negatives:
        print("NEGATIVE ENDPOINT: coefficients, proper-chain vector:", negatives, C)
    return dict(N=N, cut=Fraction(cutnum, H*H), half=Fraction(halves[top], H),
                least=Fraction(slopes[least], D), mask=masks[least],
                endpoint_slope=Fraction(slopes[top], D), con=len(con),
                conneg=sum(slopes[k] < 0 for k in con),
                conzero=sum(slopes[k] == 0 for k in con),
                coefpos=sum(x > 0 for x in poly), C=C)

# Same cut computation on the non-shape negative control.
control = sweep([0] + [1]*8 + [1 << 8, sum(1 << i for i in (*range(1, 8), 9))],
                [10, *range(1, 8), 9, 8, 0])
assert control["half"] == Fraction(-7, 8192)
print("control half, cut:", control["half"], control["cut"], flush=True)

for w in (16, 18):
    maxcut = minsl = None
    totals = [0]*6
    for N, word, lam, mu, cells in shortlist(w):
        loc = {x: i for i, x in enumerate(cells)}
        reflection = [loc[w-1-c, w-1-r] for r, c in cells]
        R = sweep(grid(cells), reflection)
        C = R["C"]
        assert R["N"] == N == row_fillings(cells, 2)
        assert 3*C[1]+3*C[2]+C[3] == row_fillings(cells, 3)
        lengths = list(mu) + [0]*(len(lam)-len(mu))
        for i in bits(R["mask"]):
            lengths[cells[i][0]] += 1
        nu = tuple(a for a in lengths if a)
        if maxcut is None or R["cut"] > maxcut[0]:
            maxcut = (R["cut"], R["half"], lam, mu, word)
        if minsl is None or R["least"] < minsl[0]:
            minsl = (R["least"], nu, mu, word)
        for i, x in enumerate((N-1, R["con"], R["conneg"], R["conzero"],
                               R["coefpos"], len(cells))):
            totals[i] += x
        print("word, ideals, cells, half, endpoint slope, least connected slope:",
              word, N, len(cells), R["half"], R["endpoint_slope"], R["least"], flush=True)
    print("WIDTH", w, "max cut, half, lambda, mu, word:", maxcut)
    print("WIDTH", w, "least connected slope, nu, mu, word:", minsl)
    print("WIDTH", w, "nonempty intervals, connected, connected negative/zero,"
          " positive endpoint coefficients, endpoint degrees:", totals, flush=True)
```
