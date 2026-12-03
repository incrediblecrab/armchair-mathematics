```python
from fractions import Fraction as R
from functools import cache
from math import prod

@cache
def gl(d):
    return prod(2**d - 2**i for i in range(d))

@cache
def sp(s):
    return 2**(s*s) * prod(4**i - 1 for i in range(1, s+1))

@cache
def orth(s, e):
    return 1 if s == 0 else sp(s) // (2**(s-1) * (2**s + e))

@cache
def gaussian(d, k):
    if not 0 <= k <= d:
        return 0
    return prod(2**d - 2**i for i in range(k)) // gl(k)

def mu(j):
    return (-1)**j * 2**(j*(j-1)//2)

# e=0 denotes a radical on which Q is nonzero; otherwise e is the
# sign of the nondegenerate quotient. The polar rank is 2s.
@cache
def iso(s, r, e):
    if e:
        return gl(r) * 2**(2*s*r) * orth(s, e)
    return (gl(r) // (2**r - 1)) * 2**(2*s*(r-1)) * sp(s)

@cache
def base_singular(s, e, k):
    if not 0 <= k <= s:
        return 0
    # Count flags one singular line at a time, then forget the flag.
    # For e=0, singular subspaces project bijectively to isotropic
    # subspaces of the symplectic quotient by the nonsingular line.
    lines = lambda h: ((2**h-e)*(2**(h-1)+e) if e else 4**h-1)
    return prod(lines(s-i) for i in range(k)) // prod(2**i-1 for i in range(1, k+1))

@cache
def singular(s, r, e, k):
    h = r - int(e == 0)  # dimension of rad(B) intersect ker(Q|rad)
    return sum(gaussian(h,j) * 2**((h-j)*(k-j)) * base_singular(s,e,k-j)
               for j in range(max(0,k-s), min(h,k)+1))

def compute(m, ambient):
    n = 2*m
    # b[d][k] = expected number of flags W <= U <= Fix(g), where
    # dim(U)=d, dim(W)=k and Q vanishes on W, for uniform g in O(Q).
    b = [[R(0) for k in range(d+1)] for d in range(n+1)]
    for s in range(m+1):
        for r in range(m-s+1):
            d = 2*s+r
            for e in (1, -1, 0):
                if (e == -1 and s == 0) or (e == 0 and r == 0):
                    continue
                if e and s+r+int(e != ambient) > m:
                    continue
                aut = iso(s,r,e)
                for k in range(s+r+1):
                    b[d][k] += R(singular(s,r,e,k), aut)

    # Subspace-lattice inversion isolates U=Fix(g).
    p, zero, sing_lines = [], [], []
    for k in range(n+1):
        ds = range(k,n+1)
        p.append(sum(mu(d-k)*gaussian(d,k)*b[d][0] for d in ds))
        zero.append(sum(mu(d-k)*b[d][k] for d in ds))
        sing_lines.append(sum(mu(d-k)*gaussian(d-1,k-1)*b[d][1] for d in ds)
                          if k else R(0))
    H = orth(m,ambient)
    assert sum(p) == 1 and sum(p[::2]) == R(1,2)
    assert all(0 <= z <= t and (H*z).denominator == (H*t).denominator == 1
               for z,t in zip(zero,p))
    even = [2*sum(p[k]*2**(i*k) for k in range(0,n+1,2)) for i in (1,2,3)]
    odd = [2*sum(sing_lines[k]*f(2**k) for k in range(1,n+1,2))
           for f in (lambda N: 1, lambda N: N-2)]
    assert even == [3,15,135+(ambient if m==3 else 0)] and odd == [1,4]
    delta = sum(z / 2**k for k,z in enumerate(zero))
    D = delta*sp(m)
    assert D.denominator == 1 and delta >= R(41,140) > R(89,325)
    return delta, D.numerator, even[2], [H*z for z in zero if z]

best = None
for m in range(3,17):
    for target in (1,-1):
        delta,D,M3,counts = compute(m,-target)
        best = min(best,(delta,m,target)) if best else (delta,m,target)
        if m <= 5:
            print("m, target, degree, |G|, D, delta:", m, target,
                  2**(m-1)*(2**m+target), sp(m), D, delta)
            if m == 3:
                print("  opposite stabilizer: even E[N^3] =", M3,
                      "; nonzero totally singular fixed-space counts by increasing dimension =",
                      [int(c) for c in counts])
        elif m in (8,12,16):
            print("m, target, floor(10^15 delta):", m, target, (10**15*delta)//1)
print("minimum for 3 <= m <= 16 (delta, m, target):", best)
print("uniform moment certificate and margin:",
      R(4096-1344*3+84*15-136,2*2835) + (1-R(4,6))/4,
      R(41,140)-R(89,325))
```
