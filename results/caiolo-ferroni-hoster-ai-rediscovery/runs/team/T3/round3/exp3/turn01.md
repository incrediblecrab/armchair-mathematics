```python
from itertools import product
from math import comb, prod

I = range(5)
slots = [{i, 5 + (i-1) % 5, 5+i} for i in I]
cuts = []
for mask in range(32):
    inside = [i for i in I if mask >> i & 1]
    cuts.append((len(set().union(*(slots[i] for i in inside))),
                 [i for i in I if i not in inside]))

# State 3 means the whole class: no matching ever uses more than three.
states = list(product(range(4), repeat=5))
rank = {c: min(b + sum(c[i] for i in outside) for b, outside in cuts)
        for c in states}
flats = [c for c in states if all(
    c[i] == 3 or rank[c[:i] + (c[i]+1,) + c[i+1:]] > rank[c] for i in I)]
index = {c: k for k, c in enumerate(flats)}
rs = [rank[c] for c in flats]
assert rs[0] == 0 and rs[-1] == 10
print("flat occupancy types by rank:", [rs.count(r) for r in range(11)])

patterns = list(product(range(3), repeat=5))
pid = {p: k for k, p in enumerate(patterns)}
edges = []
for c in flats:
    row = []
    for z in product(*(range(h+1) for h in c)):
        j = index.get(z)
        if j is None or z == c:
            continue
        p = tuple(k if h == 3 and k < 3 else 0 for h, k in zip(c, z))
        fixed = 2 ** sum(h == 2 and k == 1 for h, k in zip(c, z))
        assert rs[j] < rank[c]
        row.append((j, pid[p], fixed))
    edges.append(row)

def gamma(n):
    w = [prod(comb(h, k) for h, k in zip(n, p)) for p in patterns]
    F = [[1]]
    for r, row in zip(rs[1:], edges[1:]):
        sums = [[0] * (j+1) for j in range(r)]
        for j, p, fixed in row:
            b = sums[rs[j]]
            m = fixed * w[p]
            for k, a in enumerate(F[j]):
                b[k] += m*a
        f = [0] * (r+1)
        for j, b in enumerate(sums):
            d = r-j
            sign = (-1)**(d+1)
            for k, a in enumerate(b):
                for l in range(d+1):
                    f[k+l] += sign*a
        F.append(f)
    h = f.copy()
    xh = f.copy()
    for j, b in enumerate(sums):
        d = 10-j
        for k, a in enumerate(b):
            h[d+k] += (-1)**d * a
            xh[k] += (-1)**d * a
    assert h[-1] == 0 and xh == [0] + h[:-1]
    h.pop()
    assert h == h[::-1]
    rem = h.copy()
    g = []
    for i in range(5):
        a = rem[i]
        g.append(a)
        for k in range(10-2*i):
            rem[i+k] -= a*comb(9-2*i, k)
    assert not any(rem)
    return tuple(g)

def sizes(placement, u, v):
    n = [3]*5
    n[0], n[placement] = u, v
    return tuple(n)

for placement in (1, 2):
    vals = {(i,j): gamma(sizes(placement, i+3, j+3))
            for i,j in product(range(3), repeat=2)}
    assert all(vals[i,j] == vals[j,i] for i,j in vals)
    C = {(a,b): tuple(sum((-1)**(a+b-i-j)*comb(a,i)*comb(b,j)*vals[i,j][k]
                          for i in range(a+1) for j in range(b+1))
                      for k in range(5))
         for a,b in product(range(3), repeat=2)}
    print("placement", placement, "coefficients of binom(u-3,a)binom(v-3,b):")
    for a,b in sorted(C):
        if a <= b:
            print((a,b), C[a,b])
    for u,v in [(4,8), (7,11)]:
        predicted = tuple(sum(comb(u-3,a)*comb(v-3,b)*c[k]
                              for (a,b),c in C.items()) for k in range(5))
        assert predicted == gamma(sizes(placement, u, v))
        print("checked", (u,v), predicted)
```
