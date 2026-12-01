```python
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction

# A packed vector has two bits per coordinate, least significant coordinate first.
# Field elements 0,1,2,3 stand for 0,1,alpha,alpha+1.
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
scale = [[sum(mul[c][(v >> (2*i)) & 3] << (2*i) for i in range(5))
          for v in range(1024)] for c in range(4)]

def point_table(mixed):
    pts = []
    for v in product(range(2), repeat=4):
        if any(v):
            pts.append(sum(z << (2*i+2) for i,z in enumerate(v)))
    for v in product(range(4), repeat=4):
        y = v[0] ^ (mul[2][v[1]] if mixed else 0)
        if y in (0,1):  # absolute trace zero in GF(4)
            pts.append(1 + sum(z << (2*i+2) for i,z in enumerate(v)))
    assert len(set(pts)) == len(pts) == 143
    table = [0]*1024
    for i,p in enumerate(pts):
        table[p] = 1 << i
    return table

def rref_bases(d):
    for piv in combinations(range(5), d):
        slots = [(i,j) for i,p in enumerate(piv)
                 for j in range(p+1,5) if j not in piv]
        for vals in product(range(4), repeat=len(slots)):
            rows = [1 << (2*p) for p in piv]
            for (i,j),z in zip(slots, vals):
                rows[i] |= z << (2*j)
            yield rows

tables = [point_table(False), point_table(True)]
rankmaps = [{}, {}]
ambient = []
for d in range(6):
    count = 0
    for rows in rref_bases(d):
        count += 1
        span = [0]
        for v in rows:
            span = [u ^ scale[c][v] for c in range(4) for u in span]
        for table, ranks in zip(tables, rankmaps):
            mask = sum(table[u] for u in span)
            # The first dimension attaining this intersection is the dimension
            # of its selected columns' span; all later occurrences are redundant.
            ranks.setdefault(mask, d)
    ambient.append(count)
assert ambient == [1,341,5797,5797,341,1]
print("ambient RREF counts:", ambient, flush=True)

def invert(ranks):
    masks = sorted(ranks, key=ranks.get)
    rk = [ranks[m] for m in masks]
    assert masks[0] == 0 and rk[-1] == 5
    mu = [{0:1}]
    H = [(1,)]
    by_anchor = defaultdict(list)
    for t in range(1,len(masks)):
        m, rt = masks[t], rk[t]
        lower = [0]
        bits = m
        while bits:
            p = bits & -bits
            bits ^= p
            lower.extend(v for v in by_anchor[p]
                         if rk[v] < rt and masks[v] & m == masks[v])

        # U[w][j] = sum mu(w,v) over w <= v < t with rank(v)-rank(w)=j.
        U = {w:[0]*(rt-rk[w]) for w in lower}
        for v in lower:
            for w,u in mu[v].items():
                U[w][rk[v]-rk[w]] += u
        col = {t:1}
        ht = [0]*rt
        for w, row in U.items():
            d = rt-rk[w]
            col[w] = -sum(row)
            # Divide (-1)^d chi_rev(w,t) by x-1 using negative prefix sums.
            prefix = 0
            sign = (-1)**(d+1)
            for j,u in enumerate(row):
                prefix += u
                k = sign*prefix
                for i,h in enumerate(H[w]):
                    ht[i+j] += h*k
            assert prefix + col[w] == 0
        assert ht == ht[::-1] and ht[0] == (-1)**rt * col[0]
        H.append(tuple(ht))
        mu.append(col)
        by_anchor[m & -m].append(t)
    return H[-1], mu[-1][0]

for name, ranks in zip(("x1", "x1+alpha*x2"), rankmaps):
    print(name, "flats by rank:", sorted(Counter(ranks.values()).items()), flush=True)
    H, mobius = invert(ranks)
    a,b,c,_,_ = H
    A,B,C = a,b-4*a,c-2*b+2*a
    print(name, "mu(0,1) =", mobius, "H* ascending =", H,
          "gamma ascending =", (A,B,C), "D =", B*B-4*A*C,
          "4AC/B^2 =", Fraction(4*A*C,B*B), flush=True)
```
