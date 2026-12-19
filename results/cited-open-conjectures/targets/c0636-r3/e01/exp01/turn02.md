```python
from itertools import product
from math import comb

# A uniform certificate for the same E(t)-J(u) test, u=t-5m-1.
# Encode each J-partition in partitions missed by Lemma 3.2:
# omit the 2s (recover from u); map 3,4,...,m-5 to 4,6,8,10,12,13,...,m.
# The exceptional parts m-4,...,m-1,a,b are recorded by j copies of 11.
# Insert one 2 and fill the remaining weight with 7s and 9s.
weights = (1, 1, 1, 1, 2, 3)
def h(x):
    return sum(i*j for i, j in zip(x, weights))

# Exceptional weight is >= (m-4)h, so h<=5 when 6(m-4)>5m+1.
codes = sorted(((h(x), x) for x in product(*(range(5//w+1) for w in weights))
                if h(x) <= 5))
last = {degree: j for j, (degree, _) in enumerate(codes)}
print("number of codes; last zero-based rank by h:", len(codes), last)

# Ordinary parts cost at most 12/7 times their original weight:
# min(2i-2,i+5) achieves its largest ratio at i=7.
assert all(7*min(2*i-2, i+5) <= 12*i for i in range(3, 8))
assert 7*5 <= 5*7  # for i>=7, 7(i+5)<=12i

# Remaining padding R after the 2 and the marker 11s satisfies
# 7R >= 10m-12 + 12(m-4)h - 77j, using u<=5m+1.
# Each bound increases in m. R>=111 allows TWO paddings: represent
# R-63 by 7s and 9s, then append either nine 7s or seven 9s.
def lower7(m, degree, j):
    return 10*m - 12 + 12*(m-4)*degree - 77*j

for base in range(48, 55):
    assert any((base-9*y) >= 0 and (base-9*y) % 7 == 0 for y in range(7))
threshold = max(26, max((7*111 + 12 + 48*d + 77*j + 9 + 12*d)//(10+12*d)
                        for d, j in last.items()))
first_n = (threshold+4)//5
m0 = 5*first_n
assert 6*(m0-4) > 5*m0+1
print("threshold m; first applicable n,m:", threshold, first_n, m0)
print("padding lower bounds at m0, rounded down:",
      [lower7(m0,d,j)//7 for d,j in last.items()])
assert min(lower7(m0,d,j) for d,j in last.items()) >= 7*111

# Close the finite prefix independently, directly expanding the Gaussian
# product and both q-integer divisions, without using the layer formula.
tested = 0
least = None
for n in range(1, first_n):
    m = 5*n
    T = 10*m+2
    g = [1] + [0]*T
    for i in range(1,m+1):
        d = 5*m+i
        for t in range(T,d-1,-1):
            g[t] -= g[t-d]
        for t in range(i,T+1):
            g[t] += g[t-i]
    for d in (2*m-1,3*m-1):
        for t in range(T,0,-1):
            g[t] -= g[t-1]
        for t in range(d,T+1):
            g[t] += g[t-d]
    for t in range(5*m,T+1):
        row = (g[t],n,t)
        least = row if least is None else min(least,row)
        tested += 1
        assert g[t] > 0, row
print("direct finite prefix n=1..%d: count, minimum (C,n,t):" % (first_n-1),
      tested, least)
```
