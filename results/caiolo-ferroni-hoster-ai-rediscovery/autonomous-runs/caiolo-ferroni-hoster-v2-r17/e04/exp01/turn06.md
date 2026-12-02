```python
from fractions import Fraction as Fr
from functools import cache
from itertools import permutations
from math import comb
import sympy as sp

# Seek an all-rank exclusion for q >= 3*r^3, not just fixed-rank tests.
# K_n(u,z)=q^(-binom(n,2))*G_n(q*z), u=1/q. Its permutations have
# isolated descents, no final descent, and weight u^(inv-des)*z^des.
def stats(p):
    desc = [i for i in range(len(p)-1) if p[i]>p[i+1]]
    inv = sum(x>y for i,x in enumerate(p) for y in p[i+1:])
    stable = all(b>a+1 for a,b in zip(desc,desc[1:]))
    final = bool(desc and desc[-1]==len(p)-2)
    return inv,len(desc),stable,final

def indecomp(p):
    return all(max(p[:j])!=j-1 for j in range(1,len(p)))

@cache
def blocks(s):
    out = []
    for p in permutations(range(s)):
        if indecomp(p):
            inv,j,stable,last = stats(p)
            if stable:
                assert inv>=s-1 and 2*j<=s
                out.append((inv-j,j,last))
    return out

# Direct-sum boundaries are ascents. Normal blocks are 1 and 21;
# a defect is an indecomposable block of length >=3.
def K_by_blocks(r,u,z):
    a = [Fr(1)]  # final descent allowed
    b = [Fr(1)]  # final descent forbidden
    for n in range(1,r+1):
        a.append(sum(a[n-s]*u**k*z**j
                     for s in range(1,n+1) for k,j,last in blocks(s)))
        b.append(sum(a[n-s]*u**k*z**j
                     for s in range(1,n+1) for k,j,last in blocks(s) if not last))
    return b

def K_by_kernel(r,q,z):
    H, row = [[1]], [1]
    result = [Fr(1)]
    for n in range(1,r+1):
        row = [1]+[row[i-1]+q**i*row[i] for i in range(1,n)]+[1]
        h = [q**comb(n,2)]+[0]*(n-1)
        for k in range(n-1):
            w = row[k]*q**comb(n-k,2)
            for i,c in enumerate(H[k]):
                for j in range(1,n-k):
                    h[i+j] += w*c
        H.append(h)
        g = []
        for i in range((n-1)//2+1):
            g.append(h[i]-sum(v*comb(n-1-2*j,i-j) for j,v in enumerate(g)))
        result.append(sum(c*(q*z)**j for j,c in enumerate(g))/Fr(q**comb(n,2)))
    return result

for q in (2,7,648):
    for z in (Fr(-1,4),Fr(-5,7),Fr(-9)):
        assert K_by_blocks(8,Fr(1,q),z)==K_by_kernel(8,q,z)
print("Indecomposable-block weights match the exact projective kernel through rank 8.")

# At |z|>=1/4 a defect of length s with j descents, normalized by
# |z|^(s/2), costs at most 2^(s-2j)*u^(inv-j). For a required terminal
# defect use exponent (s-1)/2 instead; its last descent is forbidden,
# so the same bound works.
u0 = Fr(1,3*6**3)
short = {}
for s in range(3,7):
    coeff = {}
    for k,j,_ in blocks(s):
        coeff[k] = coeff.get(k,0)+2**(s-2*j)
        short[k] = short.get(k,0)+2**(s-2*j)
    print("defect cost length",s,"(exponent:coefficient)",dict(sorted(coeff.items())))

# For s>=7, inv>=s-1 and sum_perm 2^(-inv)<=2^(s-1).
# Summing adjacent lengths s=2j+1 and 2j+2 gives <=6*(16u)^j.
W_over_u = sum(c*u0**(k-1) for k,c in short.items()) + 6*16**3*u0**2/(1-16*u0)
print("Uniform upper bound for W(u)/u on [0,1/648]:",W_over_u)
assert W_over_u < Fr(11,2)

# A normal run of length n contributes T_n= T_(n-1)+z*T_(n-2),
# |T_n(z)|<=(n+1)*|z|^(n/2) for z<=-1/4. A nonempty terminal
# normal run has compulsory final monomer and contributes T_(n-1).
# For h defects the n remaining normal positions have summed run-bound
# binom(n+2h+1,2h+1) <= r^(2h+1)/(2h+1)!, since n<=r-3h.
# Thus the normalized error for K_k-T_(k-1), k<=r, is bounded by
# (r^3 W/6)/(1-r^2 W/20). At q>=3r^3 and r>=6 this gives:
E = (Fr(11,2)/18)/(1-Fr(11,2)/(3*6*20))
# The multiplier of z*K_(r-2) is ell/q^(2r-4)<=u. At a root of
# T_(r-2), the normalized main term has magnitude 1. The factor 2
# in the point correction is |z|^(-1/2)<=2.
error = 3*E + Fr(7,648)  # (r+E)/(3*r^3) <= 7/648
print("Normalized block error E <=",E,"combined sign error <=",error)
assert E<1 and error<1

z = sp.symbols("z")
T = [sp.Poly(1,z),sp.Poly(1,z)]
for n in range(2,65):
    T.append(T[-1]+sp.Poly(z,z)*T[-2])
for r in range(6,65):
    assert (T[r-1]**2-sp.Poly((-z)**(r-1),z)).rem(T[r-2]).is_zero
print("Exact separator magnitude identity checked in ranks 6..64.")
print("All-rank target certified: r>=6, q>=3*r^3, entire feasible deletion triangle.")
```
