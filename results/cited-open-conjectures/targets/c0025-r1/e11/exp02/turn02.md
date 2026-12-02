```python
from collections import Counter
from fractions import Fraction as F
from math import prod

# Independently count the rank-three derangements from the permutation action.
# Each ordered symplectic basis is the image of the standard basis under one g.
def q0(x):
    return ((x & (x >> 1) & 0b010101).bit_count() & 1)

def pair(x, y):
    return q0(x ^ y) ^ q0(x) ^ q0(y)

def mask(xs):
    return sum(1 << x for x in xs)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

V = range(64)
orth = [mask(y for y in V if not pair(x, y)) for x in V]
plus = mask(a for a in V if not q0(a))
minus = mask(a for a in V if q0(a))
# Q_a(x) = Q_0(x) + a.x; constraint Q_a(g e_i) = Q_a(e_i).
ok = [[mask(a for a in V if q0(x) == ((a & (x ^ (1 << i))).bit_count() & 1))
       for x in V] for i in range(6)]
hist = Counter()
def bases(i, space, fixed):
    for x in bits(space):
        fx = fixed & ok[i][x]
        for y in bits(space & ~orth[x]):
            f = fx & ok[i+1][y]
            if i == 4:
                hist[(f & plus).bit_count(), (f & minus).bit_count()] += 1
            else:
                bases(i+2, space & orth[x] & orth[y], f)

bases(0, mask(range(1,64)), plus | minus)
order = sum(hist.values())
assert order == 2**9 * prod(4**i-1 for i in (1,2,3))
for i, sign in enumerate(("+", "-")):
    marginal = Counter()
    for k, n in hist.items():
        marginal[k[i]] += n
    assert sum(k*n for k,n in marginal.items()) == order
    print("rank 3", sign, "degree", max(marginal), "fixed-count histogram", sorted(marginal.items()))
    print("derangements / order:", marginal[0], "/", order, "=", F(marginal[0],order))

# Recompute the rank >=8 certificate independently by counting polar forms of each rank.
def gl(n):
    return prod(2**n - 2**i for i in range(n))

def gaussian(n, r):
    return prod(2**n - 2**i for i in range(r)) // gl(r)

def weight(d):
    hist = Counter()
    for s in range(d//2 + 1):
        r = d - 2*s
        sp = 2**(s*s) * prod(4**i-1 for i in range(1,s+1))
        n_polar = gaussian(d,r) * (gl(2*s)//sp)
        if r:
            hist[2**(d-1)] += n_polar * (2**r-1) * 4**s
        for e in (+1,-1):
            n_ref = (4**s + e*2**s)//2
            if n_ref:
                hist[2**r * n_ref] += n_polar * n_ref
    assert sum(hist.values()) == 2**(d*(d+1)//2)
    return sum(n*F(z-1,z) for z,n in hist.items()) / gl(d)

def EL(t):
    coeff = [1]
    for i in range(1,t+1):
        coeff = [4**i*a-b for a,b in zip(coeff+[0],[0]+coeff)]
    moments = [prod(1+2**i for i in range(1,j+1)) for j in range(t+1)]
    return F(sum(a*b for a,b in zip(coeff,moments)),prod(4**i-1 for i in range(1,t+1)))

bound = F(0)
for d,t in [(1,5),(2,5),(3,3),(4,3),(5,1),(6,1)]:
    w = weight(d)
    bound += EL(t)*w/2
    print("d, t, weight, E[L_t]:", d, t, w, EL(t))
assert bound == F(21061139695448351,65140048370073600)
print("rank >=8 bound:", bound, "> 323/1000:", bound > F(323,1000))
print("family minimum minus Question 2.24 threshold:", F(4321,13440)-F(89,325))
```
