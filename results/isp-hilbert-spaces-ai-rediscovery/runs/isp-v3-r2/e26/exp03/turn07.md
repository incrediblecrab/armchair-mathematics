```python
from fractions import Fraction as F

def bond(j):
    q, level = j+1, 1
    while q % 3 == 0:
        q //= 3
        level *= 3
    return F(1 if q % 3 == 1 else -1, 2**level)

# General corner test, no maximal-pin or flat-residue assumption.
# d=3h. In one h-block per leg, suppose the leg is periodic with period
# l=3^s, l<=h/3. The two profiles in C^l can be completely arbitrary.
# J embeds such profiles by normalized repetition into the h-block.
for s in range(4):
    l = 3**s
    b = [F(1)]
    for j in range(l-1):
        b.append(b[-1]*bond(j))
    lam = F(1,2**l)
    L3 = F(1,2**(3+2*s))  # L = 2^(-1-2s/3); cube to stay rational.
    assert abs(b[-1]*lam)**3 == L3**l
    assert all(1 <= abs(t)**3/L3**i <= 2**(3*(l-1))
               for i,t in enumerate(b))
    for h in (3*l,9*l):
        prefix = [F(1)]
        for j in range(h-1):
            prefix.append(prefix[-1]*bond(j))
        for k in range(2*l):
            # Compute every entry of J* W_h^k J, no periodic boundary shortcut.
            compressed = [[F(0) for _ in range(l)] for _ in range(l)]
            for j in range(h-k):
                a = prefix[j+k]/prefix[j]
                assert abs(a)**3 <= 2**(3*(l-1))*L3**k
                compressed[(j+k)%l][j%l] += a/(h//l)
            for q in range(l):
                for p in range(l):
                    r = q-p
                    want = (b[q]/b[p] if k == r else
                            -(b[-1]*lam)**2*b[q]/(3*b[p]) if k == 2*l+r and r < 0 else
                            F(0))
                    assert compressed[q][p] == want
    print("l =",l,": exact compressed matrices and scaled power norm bounds verified")

# Proof at every size: put z_i=b_i/L^i. For 0<=i<l, the floor formula
# for E(i) gives 0 <= log2 |z_i| <= sum_{j=1}^s 2*3^(j-1) = l-1.
# W_h^l/L^l acts diagonally on the l low residues by the signed
# normalized tail shift U, whose first two flat moments are 0,-1/3.
# The first follows by opposite pairs of carry weights at each level.
# For the second, each unwrapped triple gives one -1 product; across
# each internal carry the two neighboring products cancel. The final
# carry is ZERO. Each entry of (W_h/L)^k for k<2l has modulus at most
# 2^(l-1) by the z-ratio and ||U||<=1; it's a weighted partial shift.
#
# For arbitrary unit profiles u,v put x_p=u_p/z_p, y_q=conj(v_q)z_q.
# S_r=sum_p x_p y_{p+r} are the coefficients of the product of the
# polynomials with coefficients reverse(x), y (index shifted by l-1).
# The exact compression gives S_r for k=r>=0 and -S_r/3 for k=2l+r,
# r<0, using the scaled powers. Thus one of these moments is large:
# ||coeff(P)||_2 <= ||coeff(P)||_1 <= 2^deg(P) Mahler(P) by factoring;
# Mahler(PQ)=Mahler(P)Mahler(Q) <= ||coeff(PQ)||_2 by Jensen/Parseval.
# Since ||x||_2 >= 2^-(l-1) and ||y||_2 >= 1, max |S_r| is at least
# 2^(-3(l-1))/sqrt(2l-1). Dividing the selected power by 2^(l-1)
# yields a contractive polynomial test of correlation >=
# 2^(-4(l-1))/(3 sqrt(2l-1)).
#
# If the periodic block components have norms a,b, the corner commutator
# trace bound consequently forces ||B_d|| >=
# a*b*2^(h-1-4(l-1))/(3 sqrt(2l-1)).
# In particular l=o(d), a,b bounded away from zero already force
# liminf (log2 ||B_d||)/d >= 1/3, even for changing complex profiles.
```
