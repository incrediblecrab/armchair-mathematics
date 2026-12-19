```python
from math import comb, prod
from collections import defaultdict
from sympy import primerange

words = ("001", "0011", "000111")
sizes = (8240, 8241, *range(8246, 8252))

def sweep(n, row, anti, word, phases, H, modulus):
    # Clip each boundary at H. All omitted binomial coefficients are zero
    # modulo modulus, including the singleton center on an even row.
    L = len(row)
    assert H < L - 1 and all(v % modulus == 0 for v in row[H:])
    j = 0 if anti else n % 2
    w = []
    for t in range(H):
        x = n - 2*t
        z = (-1 if t % 2 else 1) * row[t] * x**j % modulus
        w.append((z, z*x*x % modulus))

    p = tuple(map(int, word))
    h = len(p)
    T = tuple(sum((2*p[t % h] - anti)*w[t][i] for t in range(H))
                  % modulus for i in range(2))
    D = []
    for q in range(h):
        u = v = 0
        prefix = [(u, v)]
        for t, (g, k) in enumerate(w):
            change = 2*(p[(t+q) % h] - p[t % h])
            u, v = (u+change*g) % modulus, (v+change*k) % modulus
            prefix.append((u, v))
        D.append(prefix)

    # A clipped suffix of s boundaries at H lifts to this many ordered
    # placements in [H,L], retaining the strict inequalities a<b and c<d.
    def lifts(s):
        strict = sum(i >= 4-s for i in (0, 2))
        return comb(L-H+s-strict, s)

    survived = {}
    example = None
    for q in sorted({q for q, r in phases}):
        rs = [r for r in range(h) if (q, r) in phases]
        bins = defaultdict(list)
        counts = dict.fromkeys(rs, 0)
        for c in range(H+1):
            u, v = D[q][c]
            for a in range(c + int(c == H)):
                x, y = D[q][a]
                bins[(u-x) % modulus, (v-y) % modulus].append((a, c))
            for r in rs:
                x, y = D[r][c]
                x, y = x-T[0], y-T[1]
                for d in (range(c+1, H+1) if c < H else (H,)):
                    u, v = D[r][d]
                    matches = bins.get(((x-u) % modulus, (y-v) % modulus))
                    if not matches:
                        continue
                    if example is None:
                        example = (q, r, *matches[0], c, d)
                    if c < H:
                        counts[r] += len(matches)*lifts(int(d == H))
                    else:
                        counts[r] += sum(lifts(2 + int(b == H) + int(a == H))
                                         for a, b in matches)
        for r, count in counts.items():
            assert 0 <= count <= comb(L+2, 4)
            if count:
                survived[q, r] = count
    return survived, example

for n in sizes:
    row = [1]
    for t in range(n//2):
        row.append(row[-1]*(n-t)//(t+1))
    L = len(row)
    for anti in range(1 + n % 2):
        live = {w: {(q, r) for q in range(len(w)) for r in range(len(w))}
                for w in words}
        initial = sum(map(len, live.values())) * comb(L+2, 4)
        print("n", n, "rule", "complement" if anti else "mirror",
              "initial phase/endpoint tuples", initial, flush=True)
        for radius in (24, 64, 128, 256):
            primes = list(primerange(n-radius, n+1))
            if not primes:
                continue
            H = n - min(primes) + 1
            modulus = prod(primes)
            totals, examples = [], []
            for w in words:
                counts, ex = sweep(n, row, anti, w, live[w], H, modulus)
                live[w] = set(counts)
                totals.append(sum(counts.values()))
                if ex is not None:
                    examples.append((w, ex))
            print("  H", H, "primes", primes, "surviving tuples by word", totals,
                  flush=True)
            if not any(totals):
                break
        if any(totals):
            print("  unresolved clipped examples (word,(q,r,a,b,c,d))", examples,
                  flush=True)
```
