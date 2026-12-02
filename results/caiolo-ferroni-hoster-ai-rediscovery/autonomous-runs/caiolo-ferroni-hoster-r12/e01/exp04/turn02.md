```python
from math import comb, factorial
from collections import defaultdict

# Independent computation from flag counts (Theorem 4.9).
# W[mask][k] is the coefficient of flag-f(mask) in gamma_k.
W = [[0]*4 for _ in range(64)]
for S in range(32):
    if S & (S << 1):
        continue
    D = 63 ^ S
    for mask in range(64):
        if mask & ~D == 0:
            W[mask][S.bit_count()] += (-1)**(D.bit_count()-mask.bit_count())

def flag_table(n):
    ends = {}
    T = defaultdict(lambda: [0]*4)
    types = sorted((i+j+w,i,j,w) for w in (0,1)
                   for i in range(7) for j in range(7-i)
                   if i+j+w <= 6 and (not w or i+j))
    for r,i,j,w in types:
        counts = defaultdict(int)
        if r == 0:
            counts[0] = 1
        else:
            for (s,u,v,h), row in ends.items():
                if s >= r or u > i or v > j or h > w:
                    continue
                m = comb(i,u)*comb(j,v)
                if not w:
                    m *= 2**(i-u)*n**(j-v)
                for mask,ct in row.items():
                    counts[mask | (1 << (r-1))] += m*ct
        ends[r,i,j,w] = counts
        for mask,ct in counts.items():
            for k,c in enumerate(W[mask]):
                T[i,j][k] += ct*c
    return T

tables = {n:flag_table(n) for n in range(3,10)}
def G(a,b,n):
    return tuple(sum(comb(a,i)*comb(b,j)*v[k] for (i,j),v in tables[n].items())
                 for k in range(4))

# Give each line its own length 2+y_i. A flag chooses a column on a line
# at most once, so G is symmetric and multiaffine in the y_i. For m=a+b,
# specialize b variables to n-2 and the rest to zero. The coefficient for
# h marked lines is binom(b,h) times the coefficient for a fixed h-set.
# The latter uses at most 6-h other lines, so its degree in m is <=6-h.
def diff(rows):
    return [tuple(y-x for x,y in zip(u,v)) for u,v in zip(rows,rows[1:])]

V = {}
for h in range(7):
    vals = []
    for m in range(7,14-h):
        # With precisely h long lines, their top-degree coefficient is
        # the coefficient for marking all h. For h=0 all lines have length 2.
        row = [G(m-h,h,n) for n in range(3,4+h)]
        for _ in range(h):
            row = diff(row)
        assert all(c % factorial(h) == 0 for c in row[0])
        vals.append(tuple(c//factorial(h) for c in row[0]))
    for p in range(7-h):
        V[h,p] = vals[0]
        vals = diff(vals)

def rebuild(a,b,n):
    return tuple(sum(comb(b,h)*(n-2)**h*comb(a+b-7,p)*v[k]
                     for (h,p),v in V.items()) for k in range(4))

for m in range(7,18):
    for b in range(1,m):
        for n in (3,5,9):
            assert rebuild(m-b,b,n) == G(m-b,b,n)
assert rebuild(6,1,3) == (634,39135,169772,48048)
assert rebuild(1,6,3) == (3639,215305,903087,248303)

print("h: cubic coefficient vectors in order of p")
for h in range(7):
    print(h,[V[h,p] for p in range(7-h)])

def at(v,i,j):
    return sum(c*i**k*j**(3-k) for k,c in enumerate(v))

# Look for a common alternating-sign certificate for all 28 cubics.
for i,j in [(0,1),(-1,16),(-1,10),(-1,1),(-8,1),(-16,1)]:
    z = [at(v,i,j) for v in V.values()]
    print((i,j), "min/max of j^3 G_hp(i/j):", min(z),max(z))
```
