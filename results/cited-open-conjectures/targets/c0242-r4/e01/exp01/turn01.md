```python
from math import comb, prod

def moments(a, b, m):
    return tuple(sum((-1)**k * comb(2*m, k) * (k-m)**j
                     for k in (m-b, m-a, m, m+a, m+b))
                 for j in range(5))

def crossing(a):
    def at(j):
        b = a - 1 + 2*j
        def second(m):
            return (b*b * prod(range(m-b+1, m-a+1))
                    - a*a * prod(range(m+a+1, m+b+1)))
        lo, hi = b-1, b*(b-1)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if second(mid) >= 0:
                hi = mid
            else:
                lo = mid
        m = hi
        gap = (2*(b*b-a*a) * prod(range(m-a+1, m+1))
               - b*b * prod(range(m+1, m+a+1)))
        return b, m, gap, second(m)

    lo, hi = 0, 1
    while at(hi)[2] < 0:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        mid = (lo+hi)//2
        if at(mid)[2] >= 0:
            hi = mid
        else:
            lo = mid
    b, m, gap, s = at(hi)
    assert gap >= 0 and s >= 0 and (hi == 1 or at(hi-1)[2] < 0)
    return a, b, m, gap == 0, s == 0

rows = [crossing(a) for a in range(1, 256, 2)]
print("crossings tested; first and last:", len(rows), rows[0], rows[-1])
print("crossings with m>=4097:", sum(r[2] >= 4097 for r in rows))
print("double equalities:", [r[:3] for r in rows if r[3] and r[4]])

# Both moments zero implies R_b = a^2 / (2*(b-a)*(b+a)).
# For m >= 3b, Sylvester-Schur gives a prime p > 2b in
# [m-b+1, m+b]. It occurs on only one side of R_b, and cannot
# divide any of a, 2, b-a, b+a. Thus only m < 3b needs enumeration.
# There R_b <= (m/(m+b))^b < (3/4)^b, but the required R_b > 1/(2*b^2).
B = 32
assert 4**B > 2*B**2 * 3**B
assert 4*B**2 > 3*(B+1)**2  # b/(b+1) increases thereafter
print("tail base comparison:", 4**B, ">", 2*B**2 * 3**B)

trials, rb_hits, solutions = 0, [], []
for b in range(2, B, 2):
    for m in range(b, 3*b):
        c, cb = comb(2*m, m), comb(2*m, m-b)
        for a in range(1, b, 2):
            trials += 1
            if 2*(b*b-a*a)*cb == a*a*c:
                rb_hits.append((a, b, m))
                M = moments(a, b, m)
                if M[:4] == (0, 0, 0, 0):
                    solutions.append((a, b, m, M))
print("exhaustive residual triples:", trials)
print("necessary R_b equality:", rb_hits)
print("all double equalities and raw centered moments:", solutions)
```
