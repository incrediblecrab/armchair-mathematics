```python
from itertools import combinations, permutations, product
from math import comb

# For m=2h >= 6, take one full block L, m points from each of I,J,
# and nothing from the fourth block. Write t_I=m*u and t_J=m*v.
# The resulting coordinate sums divided by m need only be tested mod 4.
def in_interval(m, q, r, t):
    H = comb(q, 2) + comb(r, 2)
    return H <= t <= (q+r)*(m-1)-H

def templates(h):
    m = 2*h
    out = []
    for L, I, J in permutations(range(4), 3):
        for u, v, flip in product((h-1, h), range(h-2, h+2), (0, 1)):
            assert in_interval(m, h+flip, h-flip, m*u)
            assert in_interval(m, h, h, m*v)
            x = m*(2*L+I+J) + (m-1) + u + v
            if x % 4:
                continue
            coeff = [0]*8
            for i, k, t in ((L, 2, m-1), (I, 1, u), (J, 1, v)):
                coeff[2*i:2*i+2] = [k % 4, t % 4]
            # q_L=m, q_I=h+flip, q_J=h; 2*sum(q) == 2*flip mod 4.
            out.append((tuple(coeff[2:]), 2*flip))
    return out

# The window for v has endpoint slack h(h-3) in the (h,h)
# interval. The narrower u window has slack h(h-3)+2h-1 even
# for (h+1,h-1). Thus all templates are valid for every h >= 3.
for h in (3, 4, 5, 6):
    T = templates(h)
    assert T == templates(h+4)
    multiplicities = [
        sum((sum(a*b for a,b in zip(row, coeff)) + offset) % 4 == 0
            for coeff, offset in T)
        for row in product(range(4), repeat=6)
    ]
    print("h mod 4:", h % 4, "horizontal templates:", len(T),
          "parameter classes:", len(multiplicities),
          "uncovered:", multiplicities.count(0),
          "min/max witnessing templates:", (min(multiplicities), max(multiplicities)))

# Independent literal subset counts for the only two surviving n=8 cores.
for sign in (1, -1):
    core = [(2*i+j, (sign*i) % 4 + 4*b)
            for i,j,b in product(range(4), range(2), range(2))]
    counts = [0]*8
    for S in combinations(core, 7):
        if sum(x for x,y in S) % 8 == 0:
            counts[-sum(y for x,y in S) % 8] += 1
    core_hits = sum(sum(x for x,y in S) % 8 == sum(y for x,y in S) % 8 == 0
                    for S in combinations(core, 8))
    print("n=8, sign:", sign, "core zero sums:", core_hits,
          "7-point completions by singleton residue c=0,...,7:", counts)
```
