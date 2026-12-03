```python
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
            "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[var] = "1"

import math
import random
import time
import numpy as np

try:
    from threadpoolctl import threadpool_limits
    thread_limit = threadpool_limits(limits=1)
except ImportError:
    pass

# R = (Z/121)[i,u]/(i^2+1, u^2-(1+i)). Its residue field is F_(11^4):
# -1 is nonsquare mod 11, and Norm(1+i)=2 is also nonsquare mod 11.
P, M, G, nmarks = 11, 121, 55, 12
H, count = G + 1, 1 << nmarks
q = 1 + 1j

def red(z, m=M):
    return (z.real % m) + 1j * (z.imag % m)

def mul(x, y):
    a, b = x
    c, d = y
    return red(a*c + q*b*d), red(a*d + b*c)

def power(x, n):
    z = (1+0j, 0j)
    while n:
        if n & 1:
            z = mul(z, x)
        x = mul(x, x)
        n //= 2
    return z

def inverse(x):
    a, b = x
    t = red(a*a - q*b*b)
    w = pow(int(t.real*t.real + t.imag*t.imag), -1, M)
    it = red(t.conjugate()*w)
    z = red(a*it), red(-b*it)
    assert mul(x, z) == (1, 0)
    return z

def coords(x, m=M):
    a, b = x
    return tuple(int(k) % m for k in (a.real, a.imag, b.real, b.imag))

# K_g(A) = 12^g d! S_A^2 F_g(A), d=2g+|A|-1.
# Proposition 2.4 gives the division-free recursion
# K_g = (d-1) S_A^3 K_(g-1)
#     + S_A sum_{unordered B,C} sum_h binom(d-1,2h+|B|-1) K_h(B) K_(g-h)(C).
# The singleton K_0=1 incorporates the unstable convention F_0(x)=x^-2.
hv = np.array([h for g in range(H) for h in range(g+1)])
kv = np.array([g-h for g in range(H) for h in range(g+1)])
starts = np.arange(H) * (np.arange(H)+1) // 2
weights = {}
for n in range(2, nmarks+1):
    for b in range(1, n//2+1):
        weights[n,b] = np.array([
            math.comb(2*int(h+k)+n-2, 2*int(h)+b-1) % M
            for h,k in zip(hv,kv)
        ], dtype=np.float64)

plan = [[] for _ in range(count)]
for A in range(1,count):
    n = A.bit_count()
    groups = [[] for _ in range(n//2+1)]
    B = (A-1) & A
    while B:
        C = A ^ B
        b, c = B.bit_count(), C.bit_count()
        if b < c or (b == c and B < C):
            groups[b].append((B,C))
        B = (B-1) & A
    for b, pairs in enumerate(groups):
        if pairs:
            B,C = np.array(pairs, dtype=np.intp).T
            plan[A].append((B,C,weights[n,b]))

def sample(seed):
    rng = random.Random(seed)
    while True:
        xs = [(complex(rng.randrange(P),rng.randrange(P)),
               complex(rng.randrange(P),rng.randrange(P))) for _ in range(nmarks)]
        if len(set(xs)) != nmarks:
            continue
        sums = [(0j,0j)]
        for a,b in xs:
            sums += [(red(c+a),red(d+b)) for c,d in sums]
        if all(any(coords(s,P)) for s in sums[1:]):
            return xs,sums

def evaluate(sums):
    K = np.zeros((count,2,H),dtype=np.complex128)
    for A in range(1,count):
        n = A.bit_count()
        a,b = sums[A]
        alpha,beta = power((a,b),3)
        v = np.zeros(H,dtype=np.complex128)
        w = np.zeros_like(v)
        for B,C,wt in plan[A]:
            # Exact Gaussian-integer dot products: all components are integers,
            # and even the weighted antidiagonal sums have magnitude < 2^42.
            Z = K[B].reshape(-1,2*H).T @ K[C].reshape(-1,2*H)
            z0 = Z[hv,kv] + q*Z[H+hv,H+kv]
            z1 = Z[hv,H+kv] + Z[H+hv,kv]
            v += np.add.reduceat(z0*wt,starts)
            w += np.add.reduceat(z1*wt,starts)
        v,w = red(v),red(w)
        r,t = red(a*v+q*b*w),red(a*w+b*v)
        if n == 1:
            r[0] = 1
        for g in range(1,H):
            j = 2*g+n-2
            c,d = r[g-1],t[g-1]
            r[g] = red(r[g]+j*(alpha*c+q*beta*d))
            t[g] = red(t[g]+j*(alpha*d+beta*c))
        K[A,0],K[A,1] = r,t
        # Independent check: F_0(A)=S_A^(n-3), including unstable arities.
        expected = power((a,b),n-1)
        assert (r[0],t[0]) == mul(expected,(math.factorial(n-1) % M,0))
        if n == 2:
            B = A & -A
            x,y = sums[B],sums[A^B]
            xx,xy,yy = mul(x,x),mul(x,y),mul(y,y)
            z = tuple(red(xx[i]+xy[i]+yy[i]) for i in (0,1))
            # F_1(x,y)=(x^2+xy+y^2)/24.
            assert (r[1],t[1]) == mul(mul(power((a,b),2),z),(3,0))
    return tuple(K[-1,:,G])

den = 12**G * math.factorial(2*G+nmarks-1)
unit, rem = divmod(den,P**12)
assert rem == 0 and unit % P != 0
iu = pow(unit,-1,M)
print("12^55 121! / 11^12 mod 121 =",unit % M,flush=True)

for seed in (5501201,5501202,5501203,5501204):
    start = time.monotonic()
    xs,sums = sample(seed)
    k = evaluate(sums)
    si = inverse(sums[-1])
    scaled_F = mul(mul(k,(iu,0)),mul(si,si))
    scaled_N = mul(mul(k,(P*iu,0)),si)
    assert scaled_N == mul(mul(scaled_F,sums[-1]),(P,0))
    print("seed",seed,"point",[coords(x,P) for x in xs],flush=True)
    print("11^11 N mod 121",coords(scaled_N),
          "11^12 F mod 121",coords(scaled_F),
          "seconds",round(time.monotonic()-start,2),flush=True)
    if any(coords(scaled_N)):
        break
```
