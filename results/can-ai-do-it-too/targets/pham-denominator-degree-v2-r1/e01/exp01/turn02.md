```python
from collections import Counter, defaultdict
from math import comb

P = "WWBBBWWWBB"
rot = [P[j:] + P[:j] for j in range(len(P))]
assert len(set(rot)) == 10
D = 25
H = [10] + [0]*D

for word in rot:
    b = tuple(int(c == "B") for c in word)
    cap = Counter(i - b[(i-1) % 10] for i in range(1, 2*D+2))
    for u in range(3):
        if not cap[u] or u == 1-b[0] or u > 2-b[-1]:
            continue
        # Fix the first offset u. Insert all other offsets in increasing order.
        dp = {(0, 0, 1): 1}
        for v in range(2*D+1):
            nxt = defaultdict(int)
            for (a, c, n), count in dp.items():
                # Runs of v can follow the fixed first letter (if legal),
                # or a noninitial occurrence of v-2 or v-1.
                slots = a + c + int(v <= u+2)
                for m in range(min(cap[v] - int(v == u), D-n)+1):
                    if m and not slots:
                        break
                    ways = comb(slots+m-1, m) if m else 1
                    nxt[c, m, n+m] += count*ways
            dp = nxt
        for (_, _, n), count in dp.items():
            H[n] += count

# Independent direct inverse moves on actual partitions for the first 8 levels.
roots = set()
for word in rot:
    bits = word*3
    rows = (len(bits)-i+int(ch == "B") for i, ch in enumerate(bits, 1))
    roots.add(tuple(t for t in rows if t))
level = seen = roots
direct = [len(level)]
for depth in range(8):
    nxt = set()
    for part in level:
        L = len(part)
        for i, t in enumerate(part):
            if t < L-1:
                break
            if i and part[i-1] == t:
                continue
            pred = tuple(v+1 for v in part[:i]+part[i+1:]) + (1,)*(t-L+1)
            if pred not in seen:
                nxt.add(pred)
    level, seen = nxt, seen | nxt
    direct.append(len(level))

Q = [1, 0, 0, -2, -6, -9]
QH = [sum(a*H[n-i] for i, a in enumerate(Q) if i <= n) for n in range(D+1)]
print("partition levels for k=3:", direct)
print("limiting levels 0..25:", H)
print("QH coefficients 0..25:", QH)
assert direct == H[:9]
assert QH == [10, 7, 16, 10, -18, -49, 18, 6] + [0]*18

# Theorem 1.2 gives H=M/S with deg M<=20, deg S<=10, S(0)!=0.
# Hence Q*M - N*S has degree <=25: the coefficient check proves equality.
import sympy as sp
x = sp.symbols("x")
poly = lambda coeffs: sum(a*x**i for i, a in enumerate(coeffs))
print("gcd(N,Q):", sp.gcd(poly(QH), poly(Q)))
```
