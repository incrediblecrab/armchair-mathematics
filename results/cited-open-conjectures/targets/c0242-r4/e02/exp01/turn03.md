```python
from math import comb, gcd, lcm, prod
from itertools import combinations
from collections import Counter

# Independent check of the remaining 2 <= L <= 50.  L <= 1 would allow
# at most four offsets in [0,L] union [T-L,T].  No endpoint-crossing
# routine or dimension cutoff from the first search is used here.
period = [1]
for t in range(1, 200):
    period.append(lcm(period[-1], t))

counts = Counter()
by_depth = Counter()
max_dim = max_span_bound = None
hits = []
for L in range(2, 51):
    for T in range(2*L, 4*L):
        slots = sorted(set(range(1, L+1)) | set(range(T-L, T+1)))
        allowed = set(slots)
        cube = T**3
        smooth = period[T]**3

        # For an offset h of depth L, the reduced fraction U/V below
        # equals (D_0/h)/(D_h/h). Each of the latter two integers is
        # a product of three distances in [1,T]. Hence U,V <= T^3,
        # and both divide lcm(1,...,T)^3. The binomial gcd divides
        # lcm(1,...,T) by the disjoint-block argument.
        hi = 1
        while comb(hi+L, L) <= cube*period[T]:
            hi *= 2
        lo = 0
        while hi-lo > 1:
            mid = (lo+hi)//2
            if comb(mid+L, L) <= cube*period[T]:
                lo = mid
            else:
                hi = mid
        assert comb(lo+L, L) <= cube*period[T] < comb(hi+L, L)
        for A in range(hi):
            counts["margin triples"] += 1
            u, v = comb(A+T, L), comb(A+L, L)
            if u > cube*v:
                continue
            g = gcd(u, v)
            U, V = u//g, v//g
            if U > cube or V > cube or smooth % U or smooth % V:
                continue
            counts["reduced ratio survives"] += 1
            by_depth[L] += 1
            n = 2*A+T
            max_dim = max(max_dim or (0,0,0,0), (n,L,T,A))
            max_span_bound = max(max_span_bound or (0,0,0), (T,L,A))

            for h in sorted({L, T-L}):
                for x,y in combinations((s for s in slots if s != h), 2):
                    # The other three positive offsets are x < y < z.
                    # V*x*y*z = K*abs(z-h), linear on either side of h.
                    K, P = U*abs(x-h)*abs(y-h), V*x*y
                    for den in (K+P, K-P):
                        if den <= 0 or (K*h) % den:
                            continue
                        z = K*h//den
                        if z <= y or z == h or z not in allowed:
                            continue
                        assert P*z == K*abs(z-h)
                        s = (0, *sorted((h,x,y,z)))
                        if h != min(q for q in s if q in (L,T-L)):
                            continue
                        if any((b-a)%2 == 0 for a,b in zip(s,s[1:])):
                            continue
                        # Equal margins: count only one representative under reflection.
                        if s[-1] == T and s > tuple(T-i for i in reversed(s)):
                            continue
                        counts["depth-matched odd supports"] += 1
                        D = tuple(prod(abs(i-j) for j in s if j != i) for i in s)
                        ks = tuple(A+i for i in s)
                        ws = tuple(comb(n,k) for k in ks)
                        p = tuple(d*w for d,w in zip(D,ws))
                        assert p[0] == p[s.index(h)]
                        if len(set(p)) == 1:
                            M = tuple(sum((-1)**k*w*(2*k-n)**j for k,w in zip(ks,ws))
                                      for j in range(5))
                            assert M == (0,0,0,0,(-1)**A*16*p[0])
                            hits.append((n,ks,p[0],M))

print("counts:", dict(counts))
print("reduced-ratio triples by L:", sorted(by_depth.items()))
print("largest surviving (n,L,T,A):", max_dim)
print("largest surviving (T,L,A), W<=T:", max_span_bound)
print("all full hits up to reflection:", hits)
```
