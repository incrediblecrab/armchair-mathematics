```python
from math import comb, isqrt

def b(m):
    r = 3*m - (2 if m & 1 else 1)
    return (r*r - 1)//24

def hits(N, q, a):
    return [i for i in range(N) if isqrt(a + q*i)**2 == a + q*i]

# Certify the smallest excess reported among reconstructed seeds by
# checking every term of that progression directly, independently of CRT.
q, x, y, m = 2042040, 14849, 58081, 13
W, rem = divmod(y*y - x*x, q)
assert rem == 0
indices = hits(W+1, q, x*x)
assert len(indices) == m and indices[0] == 0 and indices[-1] == W
print("minimum-excess witness", dict(q=q, a=x*x, W=W, b=b(m), excess=W-b(m),
      indices=indices, hits_at_target=hits(b(m), q, x*x),
      benchmark_at_target=hits(b(m), 24, 1)))

# Recheck exhaustiveness of the bin step and the exceptional code obstruction.
exceptions = []
for s in range(1, 9):
    G = 1 << s
    for m in range(13, 2*G+1):
        nb = (b(m)+G)//(G+1)
        n, r = divmod(m, nb)
        pairs = (nb-r)*comb(n, 2) + r*comb(n+1, 2)
        if pairs <= G//2:
            exceptions.append((s, m, b(m)-1))
assert [(s,m) for s,m,_ in exceptions] == [(8,m) for m in range(13,17)]
print("bin exceptions (s,m,max span)", exceptions)

# An even 5-dimensional binary code of length 13 and minimum weight 6
# cannot have a word of weight 10 or 12: shorten to its support, where
# the dimension is at least 5-(13-w). Complementing within that support
# makes 10 impossible and forces all nonzero words of a complementary
# 3-space for w=12 to weigh 6; their total 42 is not divisible by 4.
assert 10 < 2*6 and 5-(13-10) >= 2
assert 5-(13-12) >= 4 and 7*6 % 4 != 0
moments = []
for active in range(14):
    for a8 in range(32):
        a6 = 31-a8
        if 6*a6+8*a8 == 16*active:
            pair_total = comb(6,2)*a6 + comb(8,2)*a8
            required = 8*comb(active,2)
            moments.append((active,a8,pair_total,required))
            assert pair_total < required
print("code obstruction (active,A8,pair total,required minimum)", moments)

rows = [(31,31,7936), (1,1,1280), (9701,33355,85388800),
        (2,2,13312), (30485,212540,2829332480),
        (60209,765705,45476751360)]
print("total reconstructed moduli, residues, windows", tuple(map(sum, zip(*rows))))
```
