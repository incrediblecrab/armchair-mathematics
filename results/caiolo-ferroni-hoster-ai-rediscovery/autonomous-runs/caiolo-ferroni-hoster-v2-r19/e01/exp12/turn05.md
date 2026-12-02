```python
from fractions import Fraction as F
from math import comb, prod

def projective(q, R):
    H, K, row = [[1]], [None, [1]], [1]
    for r in range(1, R + 1):
        row = [1] + [row[d-1] + q**d * row[d] for d in range(1, r)] + [1]
        if r > 1:
            k = K[-1]
            K.append([a+b for a, b in zip([-c for c in k] + [0],
                                          [0] + [q**(r-1)*c for c in k])])
        h = [0]*r
        for d in range(1, r+1):
            for i, c in enumerate(K[d]):
                for j, v in enumerate(H[r-d]):
                    h[i+j] += row[d]*c*v
        assert h == h[::-1] and h[0] == q**comb(r, 2)
        H.append(h)
    return H

def words(q, m, R):
    # Integer weights equal q^m times the positive letter weights (q-1)/q^i.
    weights = [(q-1)*q**(m-i) for i in range(1, m+1)]
    f = [[w] for w in weights]
    W = [[1]]
    for n in range(1, R+1):
        total = [sum(v[k] for v in f) for k in range(n)]
        W.append(total)
        if n == R:
            break
        prefix, new = [0]*n, []
        for w, v in zip(weights, f):
            suffix = [a-b for a, b in zip(total, prefix)]
            prefix = [a+b for a, b in zip(prefix, v)]
            # Refined recurrence: g_i = w_i (x sum_{j<=i} f_j + sum_{j>=i} f_j).
            new.append([w*(a+b) for a,b in zip(suffix+[0], [0]+prefix)])
        f = new
    return W

def lagrange(nodes, at):
    return [prod((at-b)/(a-b) for j,b in enumerate(nodes) if j != i)
            for i,a in enumerate(nodes)]

# For p_i=(q-1)/q^i and u=q^(-m), the complete homogeneous function
# h_d(p_1,...,p_m) = product_{i=0}^{d-1}(1-u*q^(-i)) / [d]_(1/q)!.
# Thus the rank-r coefficient of (1-x)/(A_m(xt)/A_m(t)-x),
# A_m(t)=product_i(1-p_i*t)^(-1), has degree at most r in u.
# Reconstruct its u=0 value from the finite positive-alphabet word model.
for q, R in [(2, 24), (3, 18), (4, 15), (5, 15)]:
    H = projective(q, R)
    W = [words(q, m, R) for m in range(R+2)]
    nodes = [F(1, q**m) for m in range(R+2)]
    qfact = 1
    for r in range(1, R+1):
        qfact *= (q**r-1)//(q-1)
        for at, target in [(F(0), H[r]),
                           (nodes[r+1], [F(qfact*c, q**((r+1)*r)) for c in W[r+1][r]])]:
            coeff = [s*F(qfact, q**(m*r))
                     for m,s in enumerate(lagrange(nodes[:r+1], at))]
            actual = [sum(a*W[m][r][k] for m,a in enumerate(coeff)) for k in range(r)]
            assert actual == target, (q,r,at)
        if (q,r) == (2,7):
            print("q=2 r=7 reconstructed H ascending:", H[r], flush=True)
    print("q",q,"ranks 1..",R,": word model at u=0 agrees coefficientwise with",
          "the defining kernel; extra finite-alphabet node also agrees", flush=True)
```
