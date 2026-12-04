```python
from math import gcd, isqrt
from sympy import integer_nthroot, primerange, factorint

# Complement the w <= 10^7 search by bounding z = uv, with NO bound on w.
# Write p^2+1 = h*w^4. Then R>1 is exactly
# h^9 p^12 (p^2-1)^4 < z^36 (p^2+1)^5.
# For p>=3, (p^2+1)^5/(p^2-1)^4 < 4*p^2, so p^5 < 2*z^18.
# For z>=3, (z^4-1)^5 > 2*z^18. Thus lifts and the trivial +/-1
# classes cannot hit. z=1 is impossible by the same bound (p=2 has q=1).
Z = 10_000_000
W = 10_000_000
small = list(primerange(5, 10001))
small = [l for l in small if l % 4 == 1]

def fourth_root(n):
    r = isqrt(isqrt(n))
    return r if r**4 == n else 0

def winning_w(n, H):
    # Return the largest odd w with n=h*w^4 and h<=H, or zero.
    h = gcd(2, n)  # v_2(p^2+1) is 0 or 1
    n //= h
    w = 1
    for l in small:
        if l*h > H:
            # Any remaining h-factor would have a prime >= l.
            return w*fourth_root(n) if h <= H else 0
        if n % l == 0:
            e = 0
            while n % l == 0:
                n //= l
                e += 1
            h *= l**(e % 4)
            w *= l**(e // 4)
    if h > H:
        return 0
    r = fourth_root(n)
    if r:
        return w*r
    cap = min(n, H//h)
    if cap <= 20_000_000:
        # Residual w is odd, so residual h == n (mod 16). Its prime
        # factors all exceed 10000. Testing composite h as well is exact.
        start = 10001 + ((n-10001) % 16)
        for t in range(start, cap+1, 16):
            if n % t == 0:
                r = fourth_root(n//t)
                if r:
                    return w*r  # t increases, hence this w is maximal
        return 0
    for l, e in factorint(n).items():
        h *= int(l)**(int(e) % 4)
        w *= int(l)**(int(e) // 4)
    return w if h <= H else 0

pairs = coarse = feasible = both = outside = 0
maxH = (0,)
hits = []
for a in range(3, isqrt(Z)+1, 2):
    A = a**4
    for b in range(a+2, Z//a+1, 2):
        if gcd(a, b) != 1:
            continue
        pairs += 1
        z = a*b
        B = b**4
        modulus = A*B
        # r=+1 mod b^4 and -1 mod a^4; the other orientation is -r.
        r = 1 + B*((-2*pow(B, -1, A)) % A)
        bound = 2*z**18
        for p, u, v in ((r, b, a), (modulus-r, a, b)):
            if p**5 >= bound:
                continue
            coarse += 1
            n = p*p+1
            lhs = z**36*n**5
            den = p**12*(n-2)**4
            if lhs <= den:
                continue
            feasible += 1
            H = int(integer_nthroot((lhs-1)//den, 9)[0])
            assert H**9*den < lhs <= (H+1)**9*den
            if H < 2:  # h=1 would put a fourth power strictly between consecutive squares
                continue
            both += 1
            if n < (W+1)**4:
                continue  # all possible w here were already exhausted in turn 2
            outside += 1
            maxH = max(maxH, (H,p,u,v))
            w = winning_w(n,H)
            if w:
                q = z*w
                U = p**4-1
                k, rem = divmod(U, q**4)
                P = p*k*q
                assert not rem and k >= 2 and gcd(p,k*q) == 1
                assert U**2 > P**3 and q**9 > p**3*U
                hits.append((p,q,k,u,v,w,U**2,P**3))
print("z cap", Z, "unordered coprime nontrivial pairs", pairs,
      "oriented roots", 2*pairs)
print("p^5<2z^18:", coarse, "H>=1:", feasible, "H>=2:", both,
      "also allowing w>10^7 by size:", outside)
print("largest H reaching cofactor test (H,p,u,v):", maxH)
print("hits:", hits)
if not hits:
    print("Combined exclusion: any odd-q positive quartic unit-defect hit",
          "must have both w >", W, "and uv >", Z, "hence q >", W*Z)
```
