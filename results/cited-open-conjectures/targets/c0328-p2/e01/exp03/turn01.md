```python
def scan():
    pairs = empty = tested = ties = drops = beyond_2c = 0
    best = best_beyond = None
    minima = {}

    for b in range(5, 25):
        limit = b * 240 // 3
        # Coefficients of 1 / prod_{i=2}^b (1-q^i); (1-q) canceled.
        den = [1] + [0] * limit
        for i in range(2, b + 1):
            for t in range(i, limit + 1):
                den[t] += den[t - i]

        for c in range(b, 241):
            if b * c % 3:
                continue
            d = b * c // 3
            pairs += 1
            empty += (d // 6 == c // 6)
            gain = den[:d + 1]
            for h in range(c + 1, c + b + 1):
                for t in range(d, h - 1, -1):
                    gain[t] -= gain[t - h]

            for j in range(d // 6, c // 6, -1):
                k = 6 * j
                B, A = gain[k], j + 1
                gap = B - A
                case = (gap, 3, b, c, d, k, B, A)
                tested += 1
                ties += (gap == 0)
                drops += (gap < 0)
                if best is None or gap < best[0]:
                    best = case
                if b not in minima or gap < minima[b]:
                    minima[b] = gap
                if k > 2 * c:
                    beyond_2c += 1
                    if best_beyond is None or gap < best_beyond[0]:
                        best_beyond = case

    print("admissible pairs, empty windows, tested ranks, ties, drops:",
          pairs, empty, tested, ties, drops)
    print("minimum gap by b:", minima)
    print("witness format: (gap,a,b,c,d,k,B,A)")
    print("global minimum:", best)
    print("ranks beyond 2c, minimum there:", beyond_2c, best_beyond)
    return best

def adjacent(r, s, k):
    # Rebuild G(r,s) itself, retaining the uncanceled i=1 denominator.
    p = [1] + [0] * k
    for i in range(1, r + 1):
        for t in range(k, s + i - 1, -1):
            p[t] -= p[t - s - i]
        for t in range(i, k + 1):
            p[t] += p[t - i]
    return p[k - 1], p[k]

gap, a, b, c, d, k, B, A = scan()
u, v = adjacent(b, c, k)
x, y = adjacent(a, d, k)
assert (v - u, y - x) == (B, A)
print("global witness at ranks k-1,k: G(b,c), G(a,d), difference:",
      (u, v), (x, y), (u - x, v - y))
```
