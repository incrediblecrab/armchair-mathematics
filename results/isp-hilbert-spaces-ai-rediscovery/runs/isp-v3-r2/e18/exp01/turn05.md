```python
# Exact finite Gram tests for u=1, including a fixed non-cylinder probe.
# Haar digits are numbered from 0. Put eta_i = 3*1_{digit i=0}-1 and
# x = sum_i 2^(-i-1)*eta_i. Independence gives ||x||²=2/3.
import sympy as sp

Q = sp.Rational

def weight(h):
    j = 0
    while h % 3 == 2:
        h //= 3
        j += 1
    return (1 if h % 3 == 0 else -1) * Q(1, 2**(3**j))

def test(m):
    d, ell = 3**m, m + 1
    L = 3*d
    ks = list(range(d, L))
    A, B = (sp.zeros(L, len(ks)) for _ in range(2))
    xbar = sp.zeros(L, 1)
    for h in range(L):
        xbar[h] = sum(Q(3*int(h // 3**i % 3 == 0)-1, 2**(i+1))
                      for i in range(ell))
        product = 1
        for k in range(1, L):
            r = (h-k) % L
            if r != L-1:
                product *= weight(r)
            if k >= d:
                (A if h >= k else B)[h, k-d] = product

    # f_k(h+Lz) = A[h,k] + B[h,k]*w_ell(z-1).
    # Swapping 1 and 2 in every digit of z negates w_ell(z-1):
    # its sign depends on the first nonzero digit of z. The swap fixes
    # every tail eta_i. Thus both probes have zero pairing with the B term.
    means = A.T * sp.ones(L, 1) / L
    probe = A.T * xbar / L
    rhs = means.row_join(probe)
    aa, bb = A.T*A/L, B.T*B/L
    # Enclose the second moment of w_ell(z-1) by conditioning on the
    # location of the first nonzero digit. All omitted terms are positive.
    mu_lo = sum(Q(2, 3**(j+1))*Q(1, 2**(2*3**(ell+j))) for j in range(2))
    mu_hi = mu_lo + Q(1, 9)*Q(1, 2**(2*3**(ell+2)))
    normpow = lambda n: abs(sp.prod(weight(i) for i in range(n)))
    t = 1/(normpow(2*d)*normpow(L))
    # Tail resolvent perturbation <= t*||W^L||²/(1-||W||²).
    tail = t*normpow(L)**2 * Q(4, 3)

    def energies(mu):
        K = sp.eye(len(ks))/t + aa + mu*bb
        correction = rhs.T * (K.inv(method="DM") * rhs)
        return [1-correction[0, 0], Q(2, 3)-correction[1, 1]]

    lo, hi = energies(mu_lo), energies(mu_hi)
    # The finite Woodbury energy increases with mu since bb is PSD.
    # Normalize by each probe's squared norm and round outwards.
    scale = 10**8
    for name, norm2, a, b in zip(("1", "x"), (1, Q(2, 3)), lo, hi):
        lower, upper = max(0, a/norm2-tail), min(1, b/norm2)
        assert lower <= upper
        print(f"n={d}, t={t}, probe={name}: "
              f"[{sp.floor(scale*lower)}, {sp.ceiling(scale*upper)}] / {scale}")

for m in (1, 2):
    test(m)
```
