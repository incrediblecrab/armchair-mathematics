```python
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, prod

# Rank-zero candidate: X = 121 + 4*x, Y = 8*y.
e = (0, 126, 672)
B = (121, 625, 2809)
assert tuple(121 + 4*t for t in e) == B
bad = (2, 3, 7, 13)

def root_factors(i):
    return tuple(e[i]-t if j != i else
                 prod(e[i]-s for k,s in enumerate(e) if k != i)
                 for j,t in enumerate(e))

def lc(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v ^= 1
    if p == 2:
        return v | {1:0, 7:2, 5:4, 3:6}[n % 8]
    return v | (2 if pow(n % p, (p-1)//2, p) != 1 else 0)

def local_image(p):
    w = 3 if p == 2 else 2
    image, witnesses = {0}, []
    def add(x, f):
        if not all(f):
            return
        a,b,c = (lc(t,p) for t in f)
        if a ^ b ^ c:
            return
        z = a | (b << w)
        if z not in image:
            image.update([v ^ z for v in image])
            witnesses.append((str(x), a, b))
    for i,t in enumerate(e):
        add(t, root_factors(i))
    for den in (1,p):
        for k in range(32):
            for t in e:
                for u in range(1,max(8,p)+1):
                    if len(image) == 1 << w:
                        return image, w, witnesses
                    n = t*den**2 + u*p**k
                    add(Fraction(n, den**2), tuple(n-s*den**2 for s in e))
    raise AssertionError((p,image))

# Outside bad, the valuations are even; at infinity x-e[0] is positive
# in the Kummer map, including the special value at the first root.
sf = [prod(c) for n in range(5) for c in combinations(bad,n)]
possible = {(a,sign*b) for a in sf for b in sf for sign in (-1,1)}
for p in bad:
    image,w,witnesses = local_image(p)
    possible = {(a,b) for a,b in possible
                if lc(a,p) | (lc(b,p) << w) in image}
    print("p", p, "local generators (x, class1, class2)", witnesses,
          "global candidates remaining", len(possible))
print("Global Kummer classes:", sorted(possible))
assert possible == {(1,1), (3,-14), (14,-39), (42,546)}

# Two good reductions. Prime-to-p torsion injects at p. The cross
# divisibility checks ensure the gcd bounds the full torsion order.
def good_order(p):
    assert len({t % p for t in e}) == 3 and p > 2
    return 1 + sum(1 for x in range(p) for y in range(p)
                   if (y*y-prod(x-t for t in e)) % p == 0)
n5,n19 = good_order(5),good_order(19)
print("Good reduction orders:", {5:n5, 19:n19}, "gcd", gcd(n5,n19))
assert n19 % 5 and n5 % 19 and gcd(n5,n19) == 4
print("All rational points on the rank-zero cubic: infinity and",
      [(x,0) for x in e])

S = (0,3,8,12,17,24,35,41,42,51,52,53,56)
pairs = [(i,j) for i,j in combinations(S,2) if i+j == 59]
D = sorted((j-i)**2 for i,j in pairs)
print("Reflected pairs:", pairs, "squared gaps:", D)
assert D == [121,625,1849,2809]
finite_X = [121+4*x for x in e]
survivors = [X for X in finite_X if X >= 59**2 and
             all(X >= d and isqrt(X-d)**2 == X-d for d in [0]+D)]
print("All finite X:", finite_X, "X >= 3481:",
      [X for X in finite_X if X >= 3481], "five-square survivors:", survivors)
benchmark = [i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i]
print("Benchmark indices at N=57:", benchmark, "count:", len(benchmark))
```
