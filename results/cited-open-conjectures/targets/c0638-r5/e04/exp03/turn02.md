```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb, factorial

centers = [(n, k) for n in range(85, 113)
           for k in range(n//2 + 2, min(64, 3*n//5) + 1)]
needed = {(n-d, j-d) for n, k in centers
          for j in (k-1, k, k+1) for d in (0, 1, 2)}
T = max(s-a for s, a in needed)
W = max(a for s, a in needed)
jobs = [[] for _ in range(T+1)]
for s, a in sorted(needed):
    jobs[s-a].append((a, factorial(s)))
sums = [[0]*len(group) for group in jobs]

# For a tail nu, H is its hook product and h[u-top] is the product
# of the first-row hooks in (u,nu). Prepending a row b gives
# H_new = H*h[b-top], h_new(u) = h(u+1)/(u+1-b): the first b hooks
# match those of (u+1,nu), and the remaining hooks telescope.
def enumerate_tails(t, top, H, h):
    for b in range(max(1, top), T-t+1):
        v = t+b
        new_H = H*h[b-top]
        for i, (a, s_fact) in enumerate(jobs[v]):
            if a >= b:
                f, rem = divmod(s_fact*(a+1-b), new_H*h[a+1-top])
                assert rem == 0
                sums[v][i] += f*f
        if v+b <= T:
            last = W+(T-v)//b
            sub = h[b+1-top:last+2-top]
            enumerate_tails(v, b, new_H, [x//i for i, x in enumerate(sub, 1)])

enumerate_tails(0, 0, 1, [factorial(i) for i in range(W+T+1)])
hook = {(t+a, a): sums[t][i] for t, group in enumerate(jobs)
        for i, (a, _) in enumerate(group)}

def coefficient(s, a):
    assert s < 2*a+2
    return sum((-1)**i * comb(2*(a+i)-1, i) * comb(s, a+i)**2 * factorial(s-a-i)
               for i in range(s-a+1))

assert hook.keys() == needed
assert all(hook[s, a] == coefficient(s, a) for s, a in needed)
print("Independent RSK/hook sums equal the coefficient counts:", len(needed), "/", len(needed))

def gap(x):
    return x[1]**2-x[0]*x[2]

stats = {}
for n, k in centers:
    j3 = range(k-1, k+2)
    p = [hook[n, j] for j in j3]
    b = [2*hook[n-1, j-1]-hook[n-2, j-2] for j in j3]
    a = [x-y for x, y in zip(p, b)]
    c = 2*a[1]*b[1]-a[0]*b[2]-b[0]*a[2]
    assert gap(p) == gap(a)+gap(b)+c and min(gap(a), gap(b)) > 0
    assert 20*p[1]**2 > 21*p[0]*p[2] and 20*c > 2*a[1]*b[1] > 0
    stats[n, k] = (Fraction(abs(a[1]-b[1]), p[1]), Fraction(p[1]**2, p[0]*p[2]),
                   Fraction(c, 2*a[1]*b[1]), Fraction(c, gap(p)))

print("R > 21/20 and C/(2*A_k*B_k) > 1/20:", len(stats), "/", len(centers))
for i, name in enumerate(("relative imbalance", "R", "C/(2AB)", "C/D(P)")):
    nk = min(stats, key=lambda nk: stats[nk][i])
    print("minimum", name, nk, "exact floor at scale 10^12:", (10**12*stats[nk][i])//1)
nk = min(stats, key=lambda nk: stats[nk][0])
print("closest split", nk, "floor(10^12*C/D(P)):", (10**12*stats[nk][3])//1)
```
