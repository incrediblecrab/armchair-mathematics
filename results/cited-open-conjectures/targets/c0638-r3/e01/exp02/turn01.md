```python
from math import comb, factorial, prod
from fractions import Fraction
from itertools import permutations
from bisect import bisect_left

def dimension(shape):
    hooks = prod(
        width - col + 1 + sum(other >= col for other in shape[row + 1:])
        for row, width in enumerate(shape)
        for col in range(1, width + 1)
    )
    q, rem = divmod(factorial(sum(shape)), hooks)
    assert rem == 0
    return q

def masses(m):
    n = 2*m
    M = {n: 1}
    for s in range(n, m-2, -1):
        M[s-1], rem = divmod(M[s]*s*s, n-s+1)
        assert rem == 0

    def W(j):
        return sum((-1)**(s-j) * comb(2*s-1, s-j) * M[s]
                   for s in range(j, n+1))

    E = sum(dimension(shape)**2 for shape in (
        (m+1, m-1), (m, m-1, 1), (m-1, m-1, 2), (m-1, m-1, 1, 1)))
    cat = comb(n, m) // (m+1)
    assert cat == dimension((m, m))
    return W(m-2)-E, W(m-1)-cat**2, W(m)

def lis(w):
    tails = []
    for x in w:
        i = bisect_left(tails, x)
        if i == len(tails):
            tails.append(x)
        else:
            tails[i] = x
    return len(tails)

# Rigorous bounds on 10^6 nC, using log(B^2/(AC)) = 2 atanh(z).
def curvature_interval(n, B2, AC):
    scale = 10**14
    t = scale*(B2-AC)//(B2+AC)
    lo, hi = Fraction(t, scale), Fraction(t+1, scale)
    assert 0 <= lo <= hi < 1
    def partial(z):
        return sum(z**i/i for i in range(1, 80, 2))
    multiplier = 2*n*10**6
    lower = multiplier*partial(lo)
    upper = multiplier*(partial(hi) + hi**81/(81*(1-hi**2)))
    return lower.__floor__(), upper.__ceil__()

direct = [0]*9
for w in permutations(range(1, 9)):
    direct[lis(w)] += 1
assert tuple(direct[2:5]) == masses(4)

# Lemma 3.8 covers m >= 66: h=m-2 >= 64 and (m-2)^2 >= 30m.
# Exhaust the complement; take additional points only to measure the trend.
samples = {4, 8, 16, 26, 32, 65, 66, 128, 256, 512, 1024}
positive = stronger = 0
for m in sorted(set(range(4, 66)) | samples):
    A, B, C = masses(m)
    assert min(A, B, C) > 0
    B2, AC = B*B, A*C
    gap = B2-AC
    if gap <= 0 or m == 4:
        print("m, triple, exact gap:", m, (A, B, C), gap)
    if m <= 65:
        positive += gap > 0
        # 2z <= log(B²/AC), so this is a sufficient integer test for nC > 6.
        stronger += 4*m*gap > 6*(B2+AC)
    if m in samples and gap > 0:
        print("m, enclosing integers for 10^6 nC:",
              m, curvature_interval(2*m, B2, AC))
print("m=4..65: cases, strict positive gaps, certified nC>6:",
      62, positive, stronger)
```
