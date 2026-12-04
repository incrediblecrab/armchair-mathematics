```python
import mpmath as mp
import numpy as np
from scipy.linalg import companion, eigvals

mp.mp.dps = 115
d = 27
sizes = (3, 9, 27)

def weight(k):
    j = 0
    while k % 3 == 2:
        k //= 3
        j += 1
    return (-1 if k % 3 else 1) * mp.power(2, -3**j)

# One common isometric coordinate model for all the Krylov columns:
# on each residue use the constant and the centered, normalized boundary weight.
sigma = mp.sqrt(mp.fsum(mp.mpf(2)/3**(h+1) * mp.power(2, -2*d*3**h)
                        for h in range(10)))
b = [mp.mpf(1)]
for j in range(d):
    b.append(b[-1]*weight(j))
C = mp.matrix(2*d, d+1)
for r in range(d):
    g, crossed = mp.mpf(1), False
    for j in range(d+1):
        C[r + d*int(crossed), j] = g/(b[j]*mp.sqrt(d))
        k = (r-j-1) % d
        if k == d-1:
            g *= sigma
            crossed = True
        else:
            g *= weight(k)

seed = C[:, 0]
def unit(n, j):
    u = mp.matrix(n, 1)
    u[j] = 1
    return u

Hs, coeffs, remainders, filtered = {}, {}, {}, {}
fmt = lambda x: mp.nstr(x, 12)
for n in sizes:
    V, u = C[:, :n], C[:, n]
    a = mp.lu_solve(V.T*V, V.T*u)
    # H is the orthogonal compression expressed in normalized
    # monomial coordinates, not the ternary cylinder compression.
    H = mp.matrix(n)
    for j in range(n-1):
        H[j+1, j] = b[j+1]/b[j]
    H[:, n-1] = (b[n]/b[n-1])*a
    Hs[n], remainders[n] = H, a
    chi = [-a[j]*b[n]/b[j] for j in range(n)] + [mp.mpf(1)]
    coeffs[n] = chi
    s = max(abs(chi[j])**(mp.mpf(1)/(n-j)) for j in range(n))
    c = [chi[j]/s**(n-j) for j in range(n+1)]
    roots = eigvals(companion(np.array(c[::-1], float)))
    dc = [j*c[j] for j in range(1, n+1)]
    ys = []
    for z in roots:
        y = mp.mpc(float(z.real), float(z.imag))
        for _ in range(7):
            y -= mp.polyval(c[::-1], y)/mp.polyval(dc[::-1], y)
        assert abs(mp.polyval(c[::-1], y)) < mp.mpf('1e-95')
        ys.append(y)
    assert min(abs(y-v) for i,y in enumerate(ys) for v in ys[:i]) > mp.mpf('1e-6')
    assert all(abs(s*y) < 1 and abs((s*y).real) > mp.mpf('1e-6') for y in ys)

    # Common contour: positive boundary of the right half unit disk.
    # Integrate f(z) (zI-H)^(-1) seed by simple residues, f=1 and f=z.
    F = [mp.matrix(2*d, 1), mp.matrix(2*d, 1)]
    Q = []
    for y in ys:
        if y.real <= 0:
            continue
        quot = [mp.mpf(0)]*n
        quot[-1] = 1
        for j in range(n-2, -1, -1):
            quot[j] = c[j+1] + y*quot[j+1]
        der = mp.polyval(dc[::-1], y)
        coords = mp.matrix([b[j]*quot[j]/(s**j*der) for j in range(n)])
        v = V*coords
        F[0] += v
        F[1] += (s*y)*v
        # The residues span ran R_n because the seed is cyclic for H.
        w = v.copy()
        for q in Q:
            w -= (q.H*w)[0]*q
        Q.append(w/mp.norm(w))
    residual = seed.copy()
    for q in Q:
        residual -= (q.H*seed)[0]*q
    print("n", n, "rank", len(Q), "dist(seed,ran R_n)", fmt(mp.norm(residual)))
    for k in (0, 1):
        print("  filter", ("1", "z")[k], "norm", fmt(mp.norm(F[k])),
              "abs seed coordinate", fmt(abs((seed.H*F[k])[0])))
    filtered[n] = F

z = mp.mpc('0.035', '0.133')
for n, m in zip(sizes, sizes[1:]):
    rn = mp.lu_solve(z*mp.eye(n)-Hs[n], unit(n,0))
    rm = mp.lu_solve(z*mp.eye(m)-Hs[m], unit(m,0))
    lhs = C[:, :m]*rm - C[:, :n]*rn
    # In the m-column basis, t represents (I-P_n)W^n seed,
    # i.e. e_n times the product of the first n Arnoldi subdiagonals.
    t = b[n]*unit(m,n)
    for j in range(n):
        t[j] -= b[n]*remainders[n][j]
    chi_z = mp.polyval(coeffs[n][::-1], z)
    rhs = C[:, :m]*mp.lu_solve(z*mp.eye(m)-Hs[m], t)/chi_z
    print((n,m), "resolvent identity relative error", fmt(mp.norm(lhs-rhs)/mp.norm(lhs)))
    for k in (0, 1):
        print("  filter", ("1", "z")[k], "difference norm",
              fmt(mp.norm(filtered[m][k]-filtered[n][k])))
```
