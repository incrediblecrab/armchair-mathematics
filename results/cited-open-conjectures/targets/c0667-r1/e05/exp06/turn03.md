```python
from fractions import Fraction as F

# Keep the same 17-vertex H and vary only z. The distance between hubs is
# d=7+(z+2)+7=z+16, and the total order is n=d+19=z+35.
# First certify a uniform tail bound, then isolate the finite prefix.
q = F(19, 48)
u = q + 1/q
b = F(14, 5)
def tau(x):
    return 5/x + 2*x/(x*x-1)
def sym_response(q, d):
    return (q + q**(d-1))/(1 + q**d)

# sym_response decreases in d, so R<u for every d>=17.
assert u - tau(u) - sym_response(q, 17) > 0
# Two disjoint induced K_{1,8}'s with no edge between them give beta>=sqrt(8).
assert b*b < 8
# On [beta,R], the antisymmetric Schur derivative is bounded by the
# head derivative plus the path-resolvent-squared norm.
derivative_bound = 1 + 5/b**2 + 2*(b*b+1)/(b*b-1)**2 + 1/(b-2)**2
assert derivative_bound < 4
# Thus g > 1/(2*p_{d-1}(u)) > (1-q^2)q^(d-1)/2.
# For C(8,n-16), Theorem 3.1 gives gap <= 7^(-(d+1)/2).
# The resulting squared ratio bound increases in d.
tail_d = 55
tail_ratio_sq = (7*(1-q*q)/2)**2 * (7*q*q)**(tail_d-1)
assert 7*q*q > 1 and tail_ratio_sq > 30**2
print("tail n >=", tail_d+19, "ratio > 30; Schur derivative bound:", derivative_bound)

# At x=m/Q, evaluate the exact signs of the two scalar Schur functions.
# Removing both hubs leaves only paths of radius <2. Hence their two
# zeros above 2, when present, are precisely the two largest eigenvalues.
B = 144
Q = 1 << B
Q2 = Q*Q
def roots(d, k=None):
    power = 1 << (B*(d-1))
    def sign(m, mode):
        m2 = m*m
        if k is None:
            num = m2*m2 - 8*m2*Q2 + 5*Q2*Q2
            den = Q*m*(m2-Q2)
        else:
            num = m2-k*Q2
            den = Q*m
        prev, cur = 0, 1
        for _ in range(d-1):
            prev, cur = cur, m*cur - (prev << (2*B))
        return num*cur - den*((prev << B) + mode*power)
    ans = []
    for mode in (1, -1):
        a, c = 2*Q, (9 if k is None else k+2)*Q
        assert sign(a, mode) < 0 < sign(c, mode)
        while c-a > 1:
            m = (a+c)//2
            v = sign(m, mode)
            if v > 0:
                c = m
            elif v < 0:
                a = m
            else:
                a = c = m
        ans.append((a,c))
    return ans

def gap(ab):
    (a,c), (e,f) = ab
    assert a>f
    return (a-f,c-e)
def quotient(A, D):
    return (F(A[0],D[1]), F(A[1],D[0]))
def enclosure(ab, scale):
    return (int(ab[0]*scale//1), int(-((-ab[1]*scale)//1)))

data = {}
for d in range(17, tail_d):
    n = d+19
    S = gap(roots(d))
    C = {k:gap(roots(n-2*k-1,k)) for k in range(3,(n-2)//2+1)}
    k = min(C, key=lambda j:C[j][0])
    assert all(C[k][1]<v[0] for j,v in C.items() if j!=k)
    # k=0,1 give P_n and k=2 gives the radius-two double fork;
    # all three have gap > n^-2 by the path formulas in Lemma 5.1.
    assert C[k][1]*n*n < Q
    ratio = quotient(S,C[k])
    assert ratio[0] > 1
    data[n] = k, ratio, S, C[k]

ranking = sorted(data, key=lambda n:data[n][1][0])
nearest = ranking[0]
assert data[nearest][1][1] < 30
assert all(data[nearest][1][1] < data[n][1][0] for n in ranking[1:])
print("nearest orders; ratio enclosures scaled by 10^6:")
for n in ranking[:6]:
    k, ratio, S, C = data[n]
    print("n,z,k:", n,n-35,k,"ratio:",enclosure(ratio,10**6))
print("nearest stretch, comet gap intervals scaled by 2^72:",
      *(enclosure((F(a,Q),F(b,Q)),1<<72) for a,b in data[nearest][2:]))
switches = [(n,data[n][0]) for n in data if n-1 not in data or data[n-1][0]!=data[n][0]]
print("optimal comet switches (n,k):", switches)
print("steps where stretch/comet ratio decreases:",
      [n for n in data if n-1 in data and data[n][1][1]<data[n-1][1][0]])
print("steps where stretch/comet ratio increases:",
      [n for n in data if n-1 in data and data[n-1][1][1]<data[n][1][0]])
```
