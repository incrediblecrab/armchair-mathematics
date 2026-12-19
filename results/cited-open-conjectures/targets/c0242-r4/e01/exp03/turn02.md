```python
from collections import Counter
from math import comb

n, m = 65524, 1023
h, L = n // 2, m // 2

def folded_row(j):
    row = [0] * m
    term = 1
    for k in range(2*j + 1):
        row[(k - j) % m] += term
        if k < 2*j:
            term = -term * (2*j - k) // (k + 1)
    return row

prev = folded_row(h - 1)
curr = [prev[(a-1) % m] + prev[(a+1) % m] - 2*prev[a] for a in range(m)]
assert curr == folded_row(h)

# Remove alternating signs from each row. Append the origin to the
# resulting planar points and check strict ordering of their edge slopes.
def positive_row(row, j):
    return [(-v if (j+a) % 2 else v) for a, v in enumerate(row[:L+1])]

def gaps(A):
    return [u-v for u, v in zip(A, A[1:])] + [2*A[-1]]

X, Y = positive_row(curr, h), positive_row(prev, h-1)
dx, dy = gaps(X), gaps(Y)
assert min(dx) > 0 and min(dy) > 0
cross = [dy[a]*dx[a+1] - dy[a+1]*dx[a] for a in range(L)]
print("starting instance: positive adjacent slope determinants / total:",
      sum(v > 0 for v in cross), len(cross))
print("determinant bit lengths, min and max:",
      min(v.bit_length() for v in cross), max(v.bit_length() for v in cross))

# The gaps themselves obey a tridiagonal integer recurrence. Check the
# transition and the minors needed to propagate strict slope ordering.
def M(i, j):
    if i == j:
        return 1 if i == 0 else 2
    if abs(i-j) == 1:
        return 2 if i == L else 1
    return 0

assert all(dx[i] == sum(M(i,j)*dy[j]
                        for j in range(max(0,i-1), min(L,i+1)+1))
           for i in range(L+1))

def minor(i, j, a, b):
    return M(i,a)*M(j,b) - M(i,b)*M(j,a)

stay = [minor(i,i+1,i,i+1) for i in range(L)]
shift = [minor(i+1,i+2,i,i+1) for i in range(L-1)]
print("adjacent principal minors:", dict(sorted(Counter(stay).items())))
print("one-step adjacent-pair shift minors:", dict(sorted(Counter(shift).items())))

# Confirm the same positivity directly at the first time it is needed,
# including both exceptional boundary rows, at smaller odd periods.
for L in range(5, 65):
    b = [1] + [0]*L
    for t in range(1, L+2):
        c = [b[0]+b[1]]
        c.extend(b[i-1]+2*b[i]+b[i+1] for i in range(1,L))
        c.append(2*b[L-1]+2*b[L])
        assert all(b[i]*c[i+1] - b[i+1]*c[i] > 0
                   for i in range(min(t,L)))
        b = c
print("exact propagation checks passed for every L from 5 through 64")

Ls = range(5, (h-1)//2+1)
print("at n=65524, admissible periods and (period, four-offset-set) choices:",
      len(Ls), sum(comb(s,4) for s in Ls))
```
