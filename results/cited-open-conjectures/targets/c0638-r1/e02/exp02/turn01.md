```python
from math import factorial, log1p
from time import monotonic
import sys
sys.set_int_max_str_digits(0)

def four_cumulatives(n, k):
    # F_j(z) = det(I_{u-v}(2 sqrt(z))); h = z - z F'_j/F_j.
    # H[s] = (s!)^2 [z^s]h, A[s] = (s!)^2 [z^s]F_j.
    rows = {j: ([0], [1]) for j in range(k-2, k+2)}
    choose = [1]
    for s in range(1, n+1):
        choose = [1] + [a+b for a,b in zip(choose, choose[1:])] + [1]
        w = [a*a for a in choose]
        for j, (H, A) in rows.items():
            if s <= j:
                H.append(0)
                A.append(s*A[-1])
                continue
            if s == j+1:
                h = s
            else:
                # Coefficients of z^2 h''' + z h'' - j^2 h'
                #                    + 4hh' - 2h - 6z(h')^2 + 4zh' = 0.
                v = (6-4*s)*s*s*H[-1]
                for a in range(j+1, (s+1)//2):
                    b = s-a
                    v += (12*a*b-4*s)*w[a]*H[a]*H[b]
                if s % 2 == 0 and s//2 > j:
                    a = s//2
                    v += (6*a*a-2*s)*w[a]*H[a]**2
                h, rem = divmod(v, s*((s-1)**2-j*j))
                assert rem == 0
            H.append(h)
            v = s*s*A[-1] - sum(w[a]*H[a]*A[s-a] for a in range(j+1,s+1))
            coeff, rem = divmod(v, s)
            assert rem == 0 and 0 < coeff <= factorial(s)
            A.append(coeff)
    return [A for H,A in rows.values()]

def check_toda(rows, n):
    # Independent bilinear radial Toda check at degree n-1 (including [z^n]F).
    from math import comb
    for L, M, R in zip(rows, rows[1:], rows[2:]):
        d = n-1
        w = [comb(d,a) for a in range(d+1)]
        lhs = sum(w[a]**2*L[a]*R[d-a] for a in range(d+1))
        rhs = sum((w[a]-(w[a-1] if a else 0))**2*M[a]*M[n-a]
                  for a in range((n+1)//2))
        assert lhs == rhs

for m in (5,6,7):
    start = monotonic()
    n, k = 15*m*m+1, 15*m+1
    rows = four_cumulatives(n,k)
    check_toda(rows,n)
    A = [row[n] for row in rows]
    L,M,R = [b-a for a,b in zip(A,A[1:])]
    assert min(L,M,R) > 0
    G = M*M-L*R
    print("m,n,k =", (m,n,k), "sign =", (G>0)-(G<0),
          "floor(10^15 G/M^2) =", 10**15*G//(M*M),
          "G mod 1000000007 =", G % 1000000007,
          "mC =", format(m*log1p(G/(L*R)), ".12f"),
          "seconds =", round(monotonic()-start,2), flush=True)
    if G <= 0:
        print("P_left, P_center, P_right, G =", (L,M,R,G), flush=True)
        break
```
