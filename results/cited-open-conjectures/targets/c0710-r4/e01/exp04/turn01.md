```python
from math import gcd, isqrt
from sympy import divisors, sqrt_mod

H = 10_000_000

def square(v):
    return isqrt(v)**2 == v

def benchmark(N):
    R = isqrt(24*N - 23)
    return R - R//2 - R//3 + R//6

# Write (sqrt(b²+120c²)-b)/c = e*s/n in lowest terms,
# with e = gcd(e*s,120), f = 120/e. Then
# b/c = (f*n²-e*s²)/(2*s*n), with cancellation g at most 2.
anchors = set()
for e in divisors(120):
    f = 120//e
    # f*n² = g*(sqrt(b²+120c²)+b)/2 <= 12H.
    for n in range(1, isqrt(12*H//f) + 1):
        if gcd(e, n) != 1:
            continue
        F = f*n*n
        lo = 1 if F <= 2*H else 1 + isqrt((F-2*H-1)//e)
        hi = min(isqrt((F-1)//e), H//n)
        for s in range(lo, hi+1):
            if gcd(s, f*n) != 1:
                continue
            B, C = F-e*s*s, 2*s*n
            g = 2 if B%2 == 0 else 1
            if max(B, C) > g*H:
                continue
            b, c = B//g, C//g
            if square(b*b + 360*c*c):
                assert gcd(b,c) == 1 and square(b*b + 120*c*c)
                anchors.add((b,c))

small = {(b,c) for b in range(1,101) for c in range(1,101)
         if gcd(b,c)==1 and square(b*b+120*c*c) and square(b*b+360*c*c)}
assert small == {(b,c) for b,c in anchors if max(b,c)<=100}
ordered = sorted(anchors, key=lambda p: (max(p), p))
print("height bound:", H, "three-anchor count:", len(ordered))
print("three-anchor (b,c), by height:", ordered)

# For b != c, exhaust ALL k, not just a cutoff:
# t² - z² = b²-c², z=c*(30k-1), for the lower late anchor.
lower, both = [], []
for b,c in ordered:
    D = b*b-c*c
    if D == 0:
        continue
    for v in divisors(abs(D)):  # v=t+z, u=t-z
        u = D//v
        if v+u <= 0 or (v-u)%2:
            continue
        z = (v-u)//2
        if (z+c)%(30*c):
            continue
        k = (z+c)//(30*c)
        if k < 3:
            continue
        hm, hp = (15*k*k-k)//2, (15*k*k+k)//2
        a, q = b*b, 120*c*c
        assert square(a+q*hm)
        lower.append((b,c,k))
        if not square(a+q*hp):
            continue
        N, R = hp+1, isqrt(a+q*hp)
        residues = sqrt_mod(a,q,all_roots=True)
        count = sum((R-r)//q - (b-1-r)//q for r in residues)
        both.append((b,c,k,N,count,benchmark(N)))
print("nonseed lower-anchor hits:", lower)
print("nonseed five-anchor hits (b,c,k,N,count,benchmark):", both)

seed = []
for k in range(3,13):
    N = (15*k*k+k)//2 + 1
    R = isqrt(1+120*(N-1))
    residues = [r for r in range(30) if (r*r-1)%120 == 0]
    count = sum((R-r)//30 - (-r)//30 for r in residues)
    seed.append((k,N,count,benchmark(N)))
print("seed residues modulo 30:", residues)
print("seed (k,N,count,benchmark):", seed)
print("N=70 square indices:", [i for i in range(70) if square(1+120*i)])
print("N=70 benchmark indices:", [i for i in range(70) if square(1+24*i)])
```
