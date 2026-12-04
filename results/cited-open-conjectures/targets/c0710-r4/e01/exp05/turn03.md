```python
from math import gcd, isqrt

H = 10_000_000

def pm(j): return j*(3*j-1)//2
def pp(j): return j*(3*j+1)//2
def anchors(k):
    return (0, 1, 2, pm(k)) + tuple(
        i for j in range(k-3, k) for i in (pm(j), pp(j)))
def square(x): return isqrt(x)**2 == x

# Bound k without setting an experimental cutoff on it. For
# f(x)=sqrt(a+q*x*(3*x-1)/2), f''(x)=q*(24*a-q)/(16*f(x)**3).
# The three required integers f(k-2), f(k-1), f(k) have a nonzero
# integer second difference: it is the integral of f''(k-2+s+t)
# over the unit square, and f'' has strict constant sign.
# Since f increases, this requires
#     256*(a+q*pm(k-2))**3 < (q*(24*a-q))**2.
# The left side increases with k. CAP fails even in the worst case:
# |24*a-q| < 24*w**2, q >= w, and w <= H.
CAP = 2*isqrt(H) + 10
assert 256*pm(CAP-2)**3 >= 24**2*H**3
minus = [pm(j) for j in range(CAP+1)]

# Precompute periodic bitmasks of k passing all anchors modulo p.
# The slope class is q/a when a is a unit square, and infinity when
# p divides a (in which case q=w**2 mod p is a unit square).
tables = []
for p in (11, 13, 17, 19, 23, 29, 31):
    qr = {x*x % p for x in range(p)}
    tile = ((1 << (p*(CAP//p+1))) - 1) // ((1 << p)-1)
    A = [anchors(k) for k in range(p)]
    masks = []
    for r in range(p+1):
        a0, q0 = (0, 1) if r == p else (1, r)
        period = sum(1 << k for k in range(p)
                     if all((a0+q0*i) % p in qr for i in A[k]))
        masks.append(period*tile)
    lookup = [[masks[(w*w*pow(v, -2, p)-1) % p if v else p]
               for w in range(p)] for v in range(p)]
    tables.append((p, lookup))

pairs = skipped = curvature_pass = local_pass = retained = excesses = 0
prefix = [0]*7
largest_k = 5

for m in range(2, isqrt(H-1)+1):
    for n in range(1+m%2, min(m-1, isqrt(H-m*m))+1, 2):
        if gcd(m, n) != 1:
            continue
        w = m*m+n*n
        v = abs(m*m-n*n-2*m*n)
        a = v*v
        q = w*w-a
        if q == 24*a:
            skipped += 1
            continue
        pairs += 1
        D2 = (q*(24*a-q))**2
        lo, hi = 5, CAP
        while hi-lo > 1:
            mid = (lo+hi)//2
            if 256*(a+q*minus[mid-2])**3 < D2:
                lo = mid
            else:
                hi = mid
        largest_k = max(largest_k, lo)
        curvature_pass += lo-5
        bits = (1 << (lo+1)) - (1 << 6)
        for p, lookup in tables:
            bits &= lookup[v % p][w % p]
            if not bits:
                break
        local_pass += bits.bit_count()
        while bits:
            bit = bits & -bits
            bits ^= bit
            k = bit.bit_length()-1
            A = anchors(k)
            assert all(square(a+i*q) for i in A[:3])
            for t, i in enumerate(A[3:]):
                if not square(a+i*q):
                    break
                prefix[t] += 1
            else:
                retained += 1
                N = pp(k)
                indices = [i for i in range(N) if square(a+i*q)]
                excesses += len(indices) > 2*k
                print("RETAINED k,w,v,N,a,q,count,benchmark,indices:",
                      k,w,v,N,a,q,len(indices),2*k,indices, flush=True)

print("All k >= 6; inclusive w bound:", H)
print("Nonbenchmark primitive pairs; benchmark pairs skipped:", pairs, skipped)
print("Largest k passing curvature; (pair,k) passing curvature:",
      largest_k, curvature_pass)
print("Passing modular filters; successive isqrt survivors:", local_pass, prefix)
print("Ten-anchor deformations; strict excesses:", retained, excesses)
```
