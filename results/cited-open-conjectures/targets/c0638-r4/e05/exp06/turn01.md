```python
from math import factorial, prod
import numpy as np
from sympy import prevprime

sizes = (9, 23**2, 24**2, 25**2)
N, J, S = max(sizes), 51, 10**24
nsfac = {n: factorial(n) for n in sizes}
H = {n: {q: [0]*(J+1) for q in (1, 2, 3)} for n in sizes}
idx = np.arange(N+2, dtype=np.int64)

def quotient(b, a, p):
    assert a[0] == 1
    if len(a) == 1:
        return b
    u = np.ones(1, dtype=np.int64)
    while len(u) < len(b):
        k = len(u)
        h = min(2*k, len(b))
        err = np.convolve(a[:h], u)[k:h] % p
        u = np.concatenate((u, (-np.convolve(err, u)[:h-k]) % p))
    return np.convolve(b, u)[:len(b)] % p

def parts(n, bound):
    if not n:
        yield ()
    for i in range(min(n, bound), 0, -1):
        for rest in parts(n-i, i):
            yield (i,) + rest

def check_small(n):
    direct = {q: [0]*(J+1) for q in (1, 2, 3)}
    for lam in parts(n, n):
        hooks = prod(w-b+sum(v>b for v in lam[a+1:])
                     for a, w in enumerate(lam) for b in range(w))
        f, rem = divmod(nsfac[n], hooks)
        assert not rem
        for q in range(1, min(3, lam.count(lam[0]))+1):
            direct[q][lam[0]] += f*f
    assert H[n] == direct and sum(direct[1]) == nsfac[n]
    print("independent hook-sum check passed at n =", n, flush=True)

def report_row(n):
    h = H[n]
    assert all(0 <= h[3][k] <= h[2][k] <= h[1][k] <= nsfac[n]
               for k in range(1, J+1))
    j = next(k for k in range(1, J) if 2*h[3][k] < h[1][k])
    print("n, first crossover j:", n, j)
    print("k, floor(10^24 H_k(3)/H_k(1)):",
          [(k, S*h[3][k]//h[1][k]) for k in range(max(1,j-2), j+2)])
    def gap(q, k):
        a = h[q]
        return a[k]**2-a[k-1]*a[k+1]
    for k in (j-1, j):
        assert 1 < k < J
        ds = [gap(q, k) for q in (3, 2, 1)]
        print("k, floors of 10^24 D_q/H_k(1)^2 (q=3,2,1):",
              k, [S*d//h[1][k]**2 for d in ds])
        print("k, floors of 10^24 D_q/H_k(q)^2 (q=3,2,1):",
              k, [S*d//h[q][k]**2 for q,d in zip((3,2,1),ds)])
        if ds[-1] < 0:
            print("COUNTEREXAMPLE n,k,P_minus,P_center,P_plus,D:",
                  n, k, *h[1][k-1:k+2], ds[-1])
    if n == 5**4:
        # n^(1/4) <= 2 sqrt(n)-k <= 3 n^(1/4).
        for q in (3, 2, 1):
            band = range(35, 46)
            from fractions import Fraction
            r,k = min((Fraction(gap(q,k), h[q][k]**2), k) for k in band)
            print("fourth-power band n=625, q, weakest k, floor(10^24 D_q/H_q^2):",
                  q, k, S*r.numerator//r.denominator)
            if q == 1:
                for k in band:
                    if gap(q,k) < 0:
                        print("COUNTEREXAMPLE:", n,k,*h[q][k-1:k+2],gap(q,k))
    print(flush=True)

# Factor the moment determinant as z^(q*j+j*(j-1)/2) c_j G_j,
# c_j = product_{i<j}(i!/(q+i)!)^2, so G_j(0)=1.
# Hankel condensation with theta=z*d/dz gives
# z G_{j-1}G_{j+1} = ((q+j)/j)^2 (G_j theta^2 G_j - (theta G_j)^2).
M, p, num_primes = 1, 1 << 26, 0
remaining = list(sizes)
while remaining:
    p = int(prevprime(p))
    assert p > N+3 and (N+2)*(p-1)**2 < 2**63
    invM = pow(M, -1, p)
    fac = [1]*(N+4)
    for i in range(1, len(fac)):
        fac[i] = fac[i-1]*i % p
    ifac = [1]*len(fac)
    ifac[-1] = pow(fac[-1], -1, p)
    for i in range(len(fac)-1, 0, -1):
        ifac[i-1] = ifac[i]*i % p
    for q in (1, 2, 3):
        a = np.ones(1, dtype=np.int64)
        f = np.array([pow(fac[q]*ifac[q+r] % p, 2, p)
                      for r in range(N-q+1)], dtype=np.int64)
        c = ifac[q]**2 % p
        for j in range(1, J+1):
            assert f[0] == 1
            for n in remaining:
                d = n-q*j
                if d >= 0:
                    residue = fac[n]**2 * c * int(f[d]) % p
                    row = H[n][q]
                    row[j] += M*((residue-row[j])*invM % p)
            if j == J:
                break
            newlen = N-q*(j+1)+1
            u = f[:newlen+1]
            t = idx[:len(u)]*u % p
            tt = idx[:len(u)]*t % p
            b = (np.convolve(u,tt)[1:newlen+1]
                 - np.convolve(t,t)[1:newlen+1]) % p
            b = b*pow((j+q)*pow(j,-1,p) % p, 2, p) % p
            a, f = f, quotient(b, a, p)
            c = c*pow(fac[j]*ifac[q+j] % p, 2, p) % p
    M *= p
    num_primes += 1
    for n in remaining[:]:
        if M > nsfac[n]:
            print("exact CRT reconstruction: n, primes, modulus bits, factorial bits:",
                  n, num_primes, M.bit_length(), nsfac[n].bit_length(), flush=True)
            if n == 9:
                check_small(n)
            else:
                report_row(n)
            remaining.remove(n)
```
