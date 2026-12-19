```python
from math import factorial
from fractions import Fraction

cases = [(m, m + gap, 2*m//3 + offset)
         for m in (48, 51, 54, 57, 60)
         for gap in (1, 2) for offset in (-1, 0, 1)]

def splits(a, b, d):
    return range(max(1, d-b), min(a, d-1) + 1)

needed = set()
for m, n, k in cases:
    for a, b in ((m-1, n+1), (m, n)):
        for w in splits(a, b, 2*k):
            needed.update(((a, w), (b, 2*k-w)))

H = max(s-w for s, w in needed)
assert H == 44
targets = [sorted((s, w) for s, w in needed if s-w == i)
           for i in range(H+1)]
A = dict.fromkeys(needed, 0)
fac = [factorial(s) for s in range(max(s for s, w in needed) + 1)]

def partitions(i, cap):
    if i == 0:
        yield ()
    else:
        for r in range(min(i, cap), 0, -1):
            for tail in partitions(i-r, r):
                yield (r,) + tail

for i, sw in enumerate(targets):
    tail_mass = 0
    for mu in partitions(i, i):
        width = mu[0] if mu else 0
        heights = [0] * width
        hooks = 1
        for row in reversed(mu):
            for j in range(row):
                heights[j] += 1
                hooks *= row-j-1 + heights[j]
        f_tail, rem = divmod(fac[i], hooks)
        assert rem == 0
        tail_mass += f_tail**2

        shifts = [height-j for j, height in enumerate(heights)]
        for s, w in sw:
            if w < width:
                continue
            first_hooks = fac[w-width]
            for shift in shifts:
                first_hooks *= w + shift
            f, rem = divmod(fac[s], hooks * first_hooks)
            assert rem == 0
            A[s, w] += f*f
    assert tail_mass == fac[i]

def coefficient(a, b, d):
    return sum(A[a, w] * A[b, d-w] for w in splits(a, b, d))

rows = []
for m, n, k in cases:
    L = coefficient(m-1, n+1, 2*k)
    B = coefficient(m, n, 2*k)
    T = A[m-1, k]*A[n+1, k] - A[m, k]*A[n, k]
    D = L-B
    rows.append((m, n, k, L, B, T, D, D-T))

print("cases, T<0, D<0, D=0, D-T>0:",
      len(rows), sum(r[5]<0 for r in rows), sum(r[6]<0 for r in rows),
      sum(r[6]==0 for r in rows), sum(r[7]>0 for r in rows))
eligible = [r for r in rows if r[5]<0 and r[7]>0]
if eligible:
    coverage = lambda r: Fraction(-r[5], r[7])
    for label, r in (("largest loss/other", max(eligible, key=coverage)),
                     ("smallest loss/other", min(eligible, key=coverage))):
        print(label, "(m,n,k,L,B,T,D,other) =", r)
print("least relative full margin:", min(rows, key=lambda r: Fraction(r[6], r[4])))
print("m n k | floor(10^6*(-T)/(D-T)) | floor(10^6*D/B)")
for m, n, k, L, B, T, D, other in rows:
    print(m, n, k, (-T*10**6)//other if other else "undefined", (D*10**6)//B)
print("Exact ledger: m n k [x^(2k)]P_(m-1)P_(n+1) [x^(2k)]P_mP_n T")
for m, n, k, L, B, T, D, other in rows:
    print(m, n, k, L, B, T)
```
