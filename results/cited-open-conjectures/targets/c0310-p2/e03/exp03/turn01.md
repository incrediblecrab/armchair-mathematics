```python
from math import comb, factorial, gcd, isqrt, prod
from functools import reduce
from time import monotonic
import sys
import numpy as np
from sympy import prevprime

sys.set_int_max_str_digits(0)
start = monotonic()

def linear_product(factors, k):
    a = [1] + [0]*k
    for b, c in factors:
        a = [b*a[0]] + [b*x + c*y for x, y in zip(a[1:], a)]
    return a

def weights(D, k):
    # Homogeneous Lagrange interpolation on v=L,...,R at (a,b)=(v-1,v).
    L = -(D//2)
    R = L+D
    P = linear_product(((1-u, u) for u in range(L, R+1)), k+1)
    w = [0]*max(R, 1-L)
    choose = 1
    for v in range(L, R+1):
        if v == 1:
            q = P[k+1]
        else:
            q = 0
            for z in P[:k+1]:
                q = (z-v*q)//(1-v)
        z = (-1 if (R-v)%2 else 1)*choose*q
        if v > 0:
            w[v-1] += z
        else:
            w[-v] += (-1 if D%2 else 1)*z
        choose = choose*(R-v)//(v-L+1)
    den = factorial(D)
    g = reduce(gcd, w, den)
    w, den = [z//g for z in w], den//g
    # Check extraction on symmetric homogeneous monomials.
    p = 1000000007
    for h in (0, k, k+1):
        val = sum((z%p)*(pow(v-1,h,p)*pow(v,D-h,p) +
                         pow(v-1,D-h,p)*pow(v,h,p))
                  for v,z in enumerate(w,1)) % p
        assert val == den*((h==k)+(D-h==k)) % p
    return w, den

def prefix(x, p):
    n = len(x)
    s = isqrt(n)+1
    a = np.ones(((n+s-1)//s, s), dtype=np.int64)
    a.ravel()[:n] = x
    for j in range(1,s):
        a[:,j] = a[:,j]*a[:,j-1] % p
    scale = 1
    for row in a:
        last = int(row[-1])
        row[:] = row*scale % p
        scale = scale*last % p
    return a.ravel()[:n]

def det_batch(A, p):
    r = len(A)
    out = np.ones(A.shape[2], dtype=np.int64)
    for i in range(r):
        missing = A[i,i] == 0
        if missing.any():
            for j in range(i+1,r):
                swap = missing & (A[j,i] != 0)
                if swap.any():
                    A[i,:,swap], A[j,:,swap] = A[j,:,swap].copy(), A[i,:,swap].copy()
                    out[swap] *= -1
                    missing[swap] = False
        x = A[i,i]
        out = out*x % p
        if i+1 == r:
            break
        inv = np.ones_like(x)
        base = x
        e = p-2
        while e:
            if e & 1:
                inv = inv*base % p
            base = base*base % p
            e >>= 1
        multiples = A[i+1:,i]*inv % p
        A[i+1:,i+1:] = (A[i+1:,i+1:] -
                          multiples[:,None,:]*A[i,i+1:]) % p
    return out

def cell(x,y):
    # Exact decimal enclosure [m*10^e, (m+1)*10^e).
    if not x:
        return (0,0)
    e = len(str(abs(x)))-len(str(y))
    if abs(x)*10**max(-e,0) < y*10**max(e,0):
        e -= 1
    e -= 6
    return (x*10**max(-e,0)//(y*10**max(e,0)), e)

def test(N,J,label):
    D = N*(N-1)//2 + sum(J)
    k = D//4
    diag = [j+i for i,j in enumerate(J)]
    T = linear_product(((n+1-h,h) for n in diag for h in range(1,n+1)), k)[k]
    edge_num = prod(factorial(j) for j in J)*prod(J[v]-J[u] for v in range(N) for u in range(v))
    edge_den = prod(factorial(n) for n in diag)
    # n*log(n+1) is convex, hence the identity permutation maximizes
    # the product at (1,1); N! times that product bounds |every coefficient|.
    B = factorial(N)*prod((n+1)**n for n in diag)
    w, den = weights(D,k)
    indices = np.arange(N)[:,None] + np.array(J)[None,:]
    ns, lookup = np.unique(indices, return_inverse=True)
    lookup = lookup.reshape(N,N)
    v = np.arange(1,len(w)+1, dtype=np.int64)
    lo = (ns[:,None]+1)*(v-1)
    hi = lo + ns[:,None]
    top = int(hi.max())
    seq = np.arange(1,top+1,dtype=np.int64)
    X, M, p, count = 0, 1, 2**30, 0
    while M <= 2*B:
        p = int(prevprime(p))
        assert p > max(top,D)
        fac = np.empty(top+1,dtype=np.int64)
        fac[0] = 1
        fac[1:] = prefix(seq,p)
        ifac = np.empty_like(fac)
        ifac[top] = pow(int(fac[top]),-1,p)
        ifac[top-1::-1] = prefix(seq[::-1],p)*ifac[top] % p
        # n! binom((n+1)v-1,n) = hi! / lo!
        f = fac[hi]*ifac[lo] % p
        A = f[lookup]
        W = np.array([z%p for z in w],dtype=np.int64)
        invden = pow(den%p,-1,p)
        if count == 0:
            dval = np.ones(len(w),dtype=np.int64)
            for i in range(N):
                dval = dval*A[i,i] % p
            assert int((W*dval % p).sum())*invden % p == T % p
            assert int(det_batch(A[:,:,:1].copy(),p)[0]) == edge_num % p
        res = int((W*det_batch(A,p) % p).sum())*invden % p
        X += M*((res-X)*pow(M%p,-1,p) % p)
        M *= p
        count += 1
    C = X if X <= M//2 else X-M
    assert abs(C) <= B
    print(label, "N,D,k", (N,D,k), "sign", (C>0)-(C<0),
          "digits", len(str(abs(C))), "primes", count,
          "C/T cell", cell(C,T), "shoulder/edge cell",cell(C*edge_den,T*edge_num),
          "C mod 10^18+3", C%(10**18+3), flush=True)
    if N == 3 or C <= 0:
        print("J =",J,"C =",C,"T =",T,flush=True)
    return C,T

for N in (3,6,9,12,15,18,21):
    if monotonic()-start > 145:
        break
    J = [N+v+N*(v>=N//3)+3*N*(v>=2*N//3) for v in range(N)]
    assert sum(J)+N*(N-1)//2 == 11*N*N//3-N
    C,T = test(N,J,"three-block")
    if C <= 0:
        break
    # Same order AND degree, so both families test the identical monomial.
    A,U = test(N,[8*N//3+v for v in range(N)],"consecutive-matched")
    if A <= 0:
        break
    print("block/matched ratio cell", cell(C*U,T*A), flush=True)
    A,U = test(N,[N+v for v in range(N)],"consecutive-gaps-deleted")
    if A <= 0:
        break
    print("block/gaps-deleted ratio cell",cell(C*U,T*A),
          "elapsed",round(monotonic()-start,1),flush=True)
```
