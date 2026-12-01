```python
from collections import Counter, defaultdict
from math import comb
import sympy as s

P = "WWBBBWWWBB"
b = tuple(int(c == "B") for c in P)
p = len(P)
x = s.symbols("x")
print("distinct rotations:", len({P[j:] + P[:j] for j in range(p)}))

# Count local words; a word containing the unique 4 admits an excursion
# into the next block immediately after that 4.
def local(rows, first):
    total, crossing = Counter(), Counter()
    def visit(rem, last, n, used4):
        total[n] += 1
        if used4:
            crossing[n] += 1
        for i, v in enumerate(rem):
            if i and v == rem[i-1]:
                continue
            if (v not in first if last is None else v > last + 2):
                continue
            visit(rem[:i] + rem[i+1:], v, n+1, used4 or v == 4)
    visit(rows, None, 0, False)
    return tuple(sum(c*x**n for n, c in h.items()) for h in (total, crossing))

C = E = 0
fresh = []
for k in (0, 5):
    rows = tuple(i+1-b[k+i] for i in range(5))
    a, y = local(rows, {1})
    fresh.append((a-1, y))
    starts = []
    for j in range(5):
        threshold = j+2-b[(k+j-1) % p]
        assert threshold < 6
        first = {v for v in rows[j:] if v <= threshold and v != rows[j]}
        starts.append(sorted(first))
        c, e = local(rows[j:], first)
        C += c
        E += e
    print("block, fresh (A,Y), rotation starts:", rows, fresh[-1], starts)

assert fresh[0] == fresh[1]
A, Y = fresh[0]
Q = 1-Y
N = s.expand(C*Q + E*A)
print("C, E:", C, E)
print("N, Q, gcd:", N, Q, s.gcd(N, Q))

# Independent bounded-degree certificate: count words through depth 25
# without using the five-row blocks or their crossing rule.
D = 25
H = [p] + [0]*D
for j in range(p):
    rows = Counter(i-b[(j+i-1) % p] for i in range(1, 2*D+2))
    for u in rows:
        if u == 1-b[j] or u > 2-b[(j-1) % p]:
            continue
        # Fix first letter u. Insert subsequent letters in increasing value.
        # A run of new v's can go after u or after an inserted v-1 or v-2.
        dp = {(0, 0, 1): 1}
        for v in range(2*D+1):
            nxt = defaultdict(int)
            cap = rows[v] - int(v == u)
            for (prev2, prev1, n), weight in dp.items():
                slots = prev2 + prev1 + int(v <= u+2)
                for m in range(min(cap, D-n)+1):
                    if m and not slots:
                        break
                    ways = comb(slots+m-1, m) if m else 1
                    nxt[prev1, m, n+m] += weight*ways
            dp = nxt
        for (_, _, n), weight in dp.items():
            H[n] += weight

qh = [sum(Q.coeff(x, i)*H[t-i] for i in range(min(t, s.degree(Q, x))+1))
      for t in range(D+1)]
print("independent level counts 0..25:", H)
print("coefficients of QH through degree 25:", qh)
assert all(qh[t] == N.coeff(x, t) for t in range(D+1))
```
