```python
from math import comb, factorial
from fractions import Fraction as Q
from sympy.polys.rings import ring
from sympy import ZZ

# A complementary uniform proof for the small-column side of the hypothesis.
# Write F_k(s)=E[X^s], X=|tr U(k)|^2, A_k=F_k-F_{k-1}, and
# J_k(s)=E[(XY)^s(X-Y)^2]/2 for independent Haar traces X,Y.
#
# Generate the second trace Y by adding one eigenangle to U(k-1).
# Weyl integration contributes (1/k)*prod_j |exp(i theta)-z_j|^2 dtheta/(2pi).
# Let r=|sum z_j|. Relative to its phase, consider [0,pi/6] and [pi/4,pi/3].
# Both have cos >=1/2, and their cosine ranges are separated by >1/8.
# Thus on one whole arc |X-Y|>=r/8, and Y>=r^2*(1+1/(k-1)) on both.
# Each arc has normalized length >=1/24. For uniform theta on either arc,
# Pr(|exp(i theta)-z_j|<e^-t)<=min(1,12*e^-t) by the chord bound.
# Integrating gives mean log chord >=-log(12e)>-log(64). Jensen thus
# lower-bounds the arc-average Vandermonde factor by 64^(-2(k-1)).
# Restrict to r>=1/2, losing at most 4^-s <= F_{k-1}(s)/2 for s>=1.
# The resulting exact inequality is
# J_k(s) >= (k/(k-1))^s F_k(s) F_{k-1}(s) / C(k).
def C(k):
    return 24576*k*64**(2*(k-1))

def quad(k):
    return 17*k*(k-1)

# At s>=quad(k), (k/(k-1))^s>=2^(17k), by Bernoulli.
# C(k)*(2k^4+k^2) < 2^(12(k-1)+17)*k^5 <= 2^(17k), since k<=2^(k-1).
# Expanding the column log-convexity minor of A_k costs at most
# (k^4+(k-1)^4)*F_k F_{k-1}. In the size-L minor there is just one
# further possible loss A_k(s) A_{k-1}(s+1) <= (k-1)^2*F_k F_{k-1}.
# Hence size-L is STRICT in this quadratic tail, for every k>=2.
assert all(C(k)*(2*k**4+k*k) < 2**(17*k) for k in range(2,501))

# For column-L and TP2 a frame-moment bound gives a cubic tail.
# Take the unit vector vec(U)/sqrt(k) in C^(k^2), and rho_s the Haar
# average of the projector onto its s-fold tensor power. Then
# tr(rho_s^2)=F_k(s)/k^(2s), by independence and Haar invariance.
# Partial trace maps rho_{s+1} to rho_s and the symmetric-space identity
# to (D_{s+1}/D_s)I_s, D_s=binom(s+k^2-1,s), by unitary invariance.
# Scaling partial trace to be unital and applying operator Schwarz gives
# tr(rho_s^2) <= (D_{s+1}/D_s)*tr(rho_{s+1}^2). Thus
#   F_k(s+1)/F_k(s) >= k^2*(s+1)/(s+k^2).
# At s=k^3 the lower bound is exactly (k-1)^2+k and it increases in s.
# Since F_{k-1}(s+1)<=(k-1)^2 F_{k-1}(s) and A_{k-1}(s)<=F_k(s),
# this proves L(s,k)>(k-1)^2 throughout s>=k^3.
# In the quadratic log-convexity tail, R_{k-1}=A_{k-1}(s+1)/A_{k-1}(s)
# is <=(k-1)^2, or its monotonicity would contradict the exponential bound.
# Therefore R_k >= L(s,k) > (k-1)^2 >= R_{k-1} >= L(s,k-1).
# Together with the already certified small columns, all three tests
# with upper column k hold at s>=k^3, for EVERY k.

# Audit both quantitative moment bounds and the resulting minors against
# independent exact Gessel coefficients, including both threshold sizes.
K = 8
N = max(quad(K), K**3)+9
ring_, y, z = ring("y,z",ZZ)
e = [ring_.one,z]
for j in range(1,K-1):
    e.append(e[j-1]-j*y*e[j])
prev,cur = [ring_.one]*K,e
det = [ring_.one,ring_.one]
for j in range(1,K):
    nxt = [(cur[d]**2-cur[abs(d-1)]*cur[d+1]).exquo(prev[d])
           for d in range(K-j)]
    det.append(nxt[0])
    prev,cur = cur,nxt

F = [[1]+[0]*N]
for k in range(1,K+1):
    terms = {}
    for (p,l),c in det[k].items():
        terms.setdefault(p,[]).append((l,int(c)))
    pm = max(terms)
    # h[n][l]=n![x^n] I_0(2x)^(k-l) I_1(2x)^l.
    h = [[1]+[0]*k]
    for n in range(1,2*N+pm+1):
        v = h[-1]
        h.append([(2*n*((k-l)*(v[l+1] if l<k else 0)+l*v[l-1]))//(n+l)
                  if n%2==l%2 else 0 for l in range(k+1)])
    fs = []
    central = 1
    for s in range(N+1):
        num,den = 0,central
        for p in range(pm+1):
            if p:
                num *= 2*s+p
                den *= 2*s+p
            num += sum(c*h[2*s+p][l] for l,c in terms.get(p,()))
        out,rem = divmod(num,den)
        assert not rem
        fs.append(out)
        central = central*(4*s+2)//(s+1)
    F.append(fs)
    assert fs[:k+1]==[factorial(s) for s in range(k+1)]
assert all(F[2][s]==comb(2*s,s)//(s+1) for s in range(N+1))
A = [F[0]]+[[x-y for x,y in zip(F[k],F[k-1])] for k in range(1,K+1)]
def B(s,k):
    return A[k][s+1]-A[k-1][s]

frame = jchecks = size = tp = col = 0
for k in range(2,K+1):
    kp,km = k,k-1
    f,p = F[k],F[k-1]
    for s in range(1,N-1):
        assert (s+k*k)*f[s+1] >= k*k*(s+1)*f[s]
        frame += 1
        J = f[s]*f[s+2]-f[s+1]**2
        assert C(k)*km*J >= kp*f[s]*p[s]
        jchecks += 1
        kp *= k
        km *= k-1
        if s >= quad(k):
            assert J > (2*k**4+k*k)*f[s]*p[s]
            assert B(s+1,k)*A[k][s] > B(s,k)*A[k][s+1]
            size += 1
        if s >= k**3:
            assert B(s,k) > (k-1)**2*A[k][s]
            assert B(s,k)*A[k-1][s] > B(s,k-1)*A[k][s]
            assert A[k][s+1]*A[k-1][s] > A[k][s]*A[k-1][s+1]
            tp += 1
            col += 1
    print("k, quadratic size threshold, cubic separation threshold,"
          " floor(1000*(L(k^3,k)-(k-1)^2)):",
          k,quad(k),k**3,1000*B(k**3,k)//A[k][k**3] - 1000*(k-1)**2)
print("Exact checks: frame bound, Weyl/J bound, quadratic size-L,"
      " cubic TP2, cubic column-L:",frame,jchecks,size,tp,col)

# Full-D corollary: if v=m-1 >=17(d-1)(d-2), every column in the
# convolution is log-convex on [v,w+1]. For i+j=d, the sequence
# A_i(s)*A_j(v+w+1-s) is log-convex, hence convex. Adding its reflection
# gives a symmetric convex sequence, nonincreasing towards the midpoint.
# This proves full D>=0 for all gaps in this uniform low-degree region.
full = 0
for d in range(3,K+2):
    v = quad(d-1)
    for w in (v+1,v+2,v+7):
        pair_sums = []
        for i in range(1,d//2+1):
            j = d-i
            z = A[i][v]*A[j][w+1]-A[i][v+1]*A[j][w]
            if j != i:
                z += A[j][v]*A[i][w+1]-A[j][v+1]*A[i][w]
            assert z>=0
            pair_sums.append(z)
        D = sum(A[i][v]*A[d-i][w+1]-A[i][v+1]*A[d-i][w]
                for i in range(1,d))
        assert D==sum(pair_sums)>0
        full += 1
print("Positive full ordered convolutions at the quadratic boundary:",full)
```
