```python
from collections import Counter
from itertools import combinations, permutations
from math import factorial

I = tuple(range(16))
T = tuple(combinations(I, 2))

def ctype(p):
    seen = 0
    lengths = []
    for x in I:
        if seen >> x & 1:
            continue
        d = 0
        while not (seen >> x & 1):
            seen |= 1 << x
            x = p[x]
            d += 1
        lengths.append(d)
    return tuple(sorted(lengths, reverse=True))

def short(typ):
    return ".".join(f"{d}^{m}" if m > 1 else str(d)
                    for d, m in Counter(typ).items())

H = Counter()
for a, b, c, d in permutations(range(1, 16), 4):
    if c == a ^ b or d in (a ^ b, a ^ c, b ^ c, a ^ b ^ c):
        continue
    L = [0]
    for v in (a, b, c, d):
        L += [x ^ v for x in L]
    assert len(set(L)) == 16
    for shift in I:
        H[ctype([x ^ shift for x in L])] += 1
assert sum(H.values()) == 322560
print("H cycle counts:", [(short(z), H[z]) for z in sorted(H)])
K = [tuple((a*x+b) % 11 if x < 11 else x for x in I)
     for a in sorted({i*i % 11 for i in range(1, 11)}) for b in range(11)]
kt = Counter(map(ctype, K))
print("K cycle counts:", [(short(z), m) for z, m in kt.items()])
for typ in kt:
    if typ == ctype(I):
        continue
    k = next(p for p in K if ctype(p) == typ)
    counts, witness = Counter(), {}
    for u, v in T:
        tk = list(k)
        tk[u], tk[v] = tk[v], tk[u]
        for i, j in T:
            stk = tk.copy()
            stk[i], stk[j] = stk[j], stk[i]
            z = ctype(stk)
            counts[z] += 1
            if z in H:
                witness.setdefault(z, ((i, j), (u, v)))
    assert sum(counts.values()) == 14400
    print("k:", short(typ), "one-line:", k)
    print("stk ordered-pair counts:", [(short(z), counts[z]) for z in sorted(counts)])
    print("intersections (type, pair count, first (s,t)):",
          [(short(z), counts[z], witness[z]) for z in sorted(witness)])
if not (set(kt) & set(H) - {ctype(I)}):
    per_parity, rem = divmod(factorial(16), 2*55*322560)
    assert rem == 0
    print("double cosets per parity:", per_parity,
          "required columns:", divmod(per_parity, len(T)))
```
