```python
from math import comb

def kernel(s):
    return ([{0: 1, 1: 1}]
            + [{i-1: 1, i: 2, i+1: 1} for i in range(1, s)]
            + [{s-1: 2, s: 2}])

def minor(T, i, j, k, l):
    return (T[i].get(k, 0)*T[j].get(l, 0)
            - T[i].get(l, 0)*T[j].get(k, 0))

def advance(d):
    return ([d[0] + d[1]]
            + [x + 2*y + z for x, y, z in zip(d, d[1:], d[2:])]
            + [2*(d[-2] + d[-1])])

def folded_gaps(r, m):
    c = [0]*m
    for j in range(2*r+1):
        c[(j-r) % m] += (-1)**j * comb(2*r, j)
    g = [(-1)**(r+a)*c[a] for a in range(m//2+1)]
    return [x-y for x, y in zip(g, g[1:])] + [2*g[-1]]

def wedges(d, e):
    return [x*v-y*u for x, y, u, v in zip(d, d[1:], e, e[1:])]

stays, shifts = set(), set()
periods = threshold_minors = 0
for m in range(13, 514, 2):
    s = m//2
    T = kernel(s)
    # A negative determinant requires a nonzero antidiagonal product.
    # Rows more than two apart have ordered, disjoint supports.
    for i in range(s):
        for j in range(i+1, min(i+2, s)+1):
            for l in T[i]:
                for k in T[j]:
                    if k < l:
                        assert (j, k, l) == (i+1, i, i+1)
                        assert minor(T, i, j, k, l) > 0
        stays.add(minor(T, i, i+1, i, i+1))
        if i+2 <= s:
            shifts.add(minor(T, i+1, i+2, i, i+1))

    d = [1] + [0]*s
    assert wedges(d, advance(d)) == [1] + [0]*(s-1)
    for _ in range(s-2):
        d = advance(d)
    e = advance(d)
    f = advance(e)
    assert wedges(d, e)[-1] == 0
    assert min(wedges(e, f)) > 0
    assert min(f) > 0
    assert e == folded_gaps(s-1, m) and f == folded_gaps(s, m)
    threshold_minors += s
    periods += 1

print("Adjacent principal minors of the gap kernel:", sorted(stays))
print("Minors shifting an adjacent pair one position right:", sorted(shifts))
print("Exact folded-binomial checks: periods =", periods,
      "strict adjacent minors at r=(m-3)/2 =", threshold_minors)
```
