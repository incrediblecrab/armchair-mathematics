```python
from math import comb
from collections import Counter

H, s, cutoff = 13, 6, 5760

def S(d, k):
    return sum(comb(d, j) for j in range(k + 1))

# Compute the interior counts from the shifted diagonal test rather than
# assuming that the H=12 counts double.
words = Counter()
for u in range(1 << H):
    k = peak = 0
    for h in range(1, H + 1):
        k += (u >> (h - 1)) & 1
        peak = max(peak, 2*k - h)
    words[k, peak] += 1

N = []
for r in range(s):
    totals = {
        sum(mult for (k, peak), mult in words.items()
            if peak >= max(2*a, 2*k + 2*(r-a) - H))
        for a in range(r + 1)
    }
    assert len(totals) == 1
    N.append(totals.pop())

def W(z):
    return sum(nj * comb(z, j) for j, nj in enumerate(N))

# Nonnegative forward differences at cutoff certify this polynomial
# inequality for every integer M >= cutoff by Newton expansion.
v = [8*m**5 - W(2*m) for m in range(cutoff, cutoff + 6)]
diff = []
while v:
    diff.append(v[0])
    v = [b-a for a, b in zip(v, v[1:])]
assert all(d > 0 for d in diff) and cutoff == 8*720
print("Interior N:", N, "cutoff forward differences:", diff, flush=True)

T = [tuple(S(t + 2*i, i) for i in range(s + 1)) for t in range(cutoff)]
C = [tuple(comb(t, j) for j in range(8)) for t in range(cutoff + 15)]
weights = [W(z) for z in range(2*cutoff)]

def benchmark(p, q):
    return 2*max(a*b for a, b in zip(T[p], reversed(T[q])))

def shell(p, q, i):
    c = 7-i
    x, y = p+2*i, q+2*c-1
    # Multiply the EKR densities by both rank sizes before taking
    # the maximum; both star sizes are integers, including for j=0.
    base = T[p][i] * sum(C[y][:c])
    return base + sum(
        max((C[x-1][j-1] if j else 0)*C[y][c], C[x][j]*C[y-1][c-1])
        for j in range(i+1)
    )

no_pin = []
pin_count = Counter()
pin_examples = []
max_pin_gap = None
gate_pairs = 0
for q in range(2, cutoff):
    half_lower = T[q][s]
    if weights[2*q] <= half_lower:
        continue
    for p in range(2, q+1):
        w = weights[p+q]
        if w <= half_lower:
            continue
        P = benchmark(p, q)
        # One pin weighs at most P/2 by its corresponding product split.
        # Cases with two or more pins are separate in the logged reduction.
        if 2*w <= P:
            continue
        gate_pairs += 1
        if w > P:
            no_pin.append((p, q, P, w))
        for l, r in (((p, q), (q, p)) if p != q else ((p, q),)):
            for i in range(max(0, s-r), min(s, l)+1):
                pin_count["feasible after pair gate"] += 1
                pw = C[l][i]*C[r][s-i]
                if w + pw <= P:
                    pin_count["closed by interior plus pin"] += 1
                    continue
                B = shell(l, r, i)
                if B <= P:
                    pin_count["closed by shell"] += 1
                    continue
                pin_count["still open"] += 1
                item = (l, r, i, P, B, min(B, w+pw)-P)
                if len(pin_examples) < 15:
                    pin_examples.append(item)
                if max_pin_gap is None or item[-1] > max_pin_gap[-1]:
                    max_pin_gap = item

print("Finite unordered pairs with W>P/2:", gate_pairs)
print("Oriented short pins (reverse complement covers long pins):", dict(pin_count))
print("Open pin examples (p,q,i,P,shell,remaining upper gap):", pin_examples)
print("Largest remaining pin upper gap:", max_pin_gap)
print("No-pin pairs with W>P:", len(no_pin),
      "largest q:", max((row[1] for row in no_pin), default=None))
for p, q in ((2,2), (2,3), (2,4), (3,3)):
    P = benchmark(p, q)
    print("Priority", (p,q), "P", P, "interior weight", weights[p+q],
          "feasible oriented short-pin bounds",
          [(l,r,i,shell(l,r,i)) for l,r in sorted({(p,q),(q,p)})
           for i in range(max(0,s-r),min(s,l)+1)])
```
