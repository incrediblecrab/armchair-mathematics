```python
# Exact lower-half first differences from the paper's Gaussian product.
def increments(factors, shift, H):
    if shift > H or any(v < 0 for pair in factors for v in pair):
        return [0] * (H + 1)
    h = H - shift
    p = [1] + [0] * h
    for x, y in factors:
        x, y = sorted((x, y))
        for i in range(1, x + 1):
            for k in range(i, h + 1):
                p[k] += p[k - i]
            e = y + i
            for k in range(h, e - 1, -1):
                p[k] -= p[k - e]
    return [0] * shift + [p[0]] + [p[k] - p[k - 1] for k in range(1, h + 1)]

def term23(parts, s, H):
    shift = sum(v * (v - 1) for v in parts)
    factors = []
    prefix = 0
    for i, (v, w) in enumerate(zip(parts, parts[1:] + [0]), 1):
        prefix += v
        if v > w:
            factors.append((v - w, i * (s + 2) - 2 * prefix))
    return increments(factors, shift, H)

cases = ranks = intervals = central_ties = 0
min_margin = None
tie_examples = []
for m in range(2, 13):
    for s in range(4, 33):
        r, d = 3 * m, m * s
        H = 3 * d // 2
        big = increments([(r, s)], 0, H)
        small = increments([(3, d)], 0, H)
        S = [u - v for u, v in zip(big, small)]
        if min(S) < 0:
            k = next(k for k, v in enumerate(S) if v < 0)
            print("COUNTEREXAMPLE (a,b,c,d), k, E_big, E_small, adjacent difference coefficients:",
                  (3, s, r, d), k, big[k], small[k], sum(S[:k]), sum(S[:k+1]))
            raise SystemExit

        tail = term23([3] * m, s, H)
        assert tail == increments([(3, d - 4*m)], 6*m, H), (m, s, "tail")
        required = tail.copy()
        selected = tail.copy()
        for g in range(m):
            ones = r - 3*g
            group = term23([3]*g + [1]*ones, s, H)
            assert group[6*g] == 1, (m, s, g, "singleton")
            for j in range(1, m-g+1):
                parts = [3]*g + [2]*j + [1]*(ones - 2*j)
                term = term23(parts, s, H)
                L = 6*g + 2*j
                A = g*(s-4)
                B = (g+j)*s - 4*g - 2*j
                C = (r-2*g-j)*s - 4*g - 2*j
                assert C >= B >= 2 and L+B <= H, (m, s, g, j, "bounds")
                assert all(term[L+t] == 1 + min(A, t) for t in range(B+1)), (
                    m, s, g, j, "interval increments")
                group = [u + v for u, v in zip(group, term)]
                intervals += 1
            for k in range(H+1):
                need = int(k == 6*g or 6*g+2 <= k <= d+2*g)
                assert group[k] >= need, (m, s, g, k, "uncovered demand")
                required[k] += need
                selected[k] += group[k]
        assert required == small, (m, s, "width-three iteration")
        assert all(u >= v for u, v in zip(big, selected)), (m, s, "unused terms")

        cases += 1
        ranks += H+1
        lo = min(S[4:])
        min_margin = lo if min_margin is None else min(min_margin, lo)
        if S[H] == 0:
            central_ties += 1
            if len(tie_examples) < 5:
                tie_examples.append(((3, s, r, d), H, big[H], small[H]))
        if (m, s) in ((2, 4), (2, 5)):
            print("example (a,b,c,d), S[0..H]:", (3, s, r, d), S)
print("m=2..12, s=4..32; cases, lower-half ranks, certified intervals:",
      cases, ranks, intervals)
print("minimum S for k>=4:", min_margin, "central ties:", central_ties)
print("central ties ((a,b,c,d), k, E_big, E_small):", tie_examples)
```
