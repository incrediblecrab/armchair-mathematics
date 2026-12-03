```python
from fractions import Fraction as Q
from itertools import combinations
from math import prod
from collections import defaultdict

# Certify the annulus without assuming the earlier zero-free-disk computation.
# Reduce to odd squarefree order by Phi_{2s}(x)=Phi_s(-x) and radical lifting.
# For odd d>=3, arcsin(v) <= v + v^3/(3*(1-v^2)), v=r^d.
r = Q(71,100)
tail = r**3/(1-r**2) + r**9/(3*(1-r**6)**2)
assert tail < Q(3,4) and 1-Q(3,4)**2/2 > r
# Thus cos(tail)>r, so arcsin(r)+tail < pi/2. All Phi_t have positive
# real part in this disk, including the pure 2-power cases.
print("Annulus certificate: angular tail <=", tail, "< 3/4; cos(3/4) >= 23/32 > 71/100")

# Independently simplify the uniform analytic cutoff for the ten Schur survivors.
rho = Q(169,128)
u = 1/rho
B = (1-u**8/(1-u))*prod(1-u**j for j in range(1,8))
assert rho**5 > 4 and B > Q(1,128)
# sqrt(|Res|)>8 if (2/5)D > 16+log2(nm)+log2(A_t).
# For k>=2, the even nonempty subsets of primes have product of their
# subset-products rad(t)^(2^(k-2)); hence A_t <= 4*(t/4)^(2^(k-2)).
# For k=1, A_t<=2.
for lo,hi,k,min_phi_next,bits in [
    (192,383,4,prod(p-1 for p in (2,3,5,7,11)),11),
    (384,4095,5,prod(p-1 for p in (2,3,5,7,11,13)),15)
]:
    assert hi < min_phi_next and (k+1)*hi < 2**bits
    loss = 16 + 2*bits + 2 + (bits-2)*2**(k-2)
    assert Q(2,5)*lo > loss
    print("D interval", (lo,hi), "upper loss bits",loss)
# For s=D^(1/3)>=16, log2(2D)<=s: 2^s/(2s^3) is increasing there.
# Also 2^omega<=5s and t<=2D^2. The crude derivative bound yields
# log2(A_t)<=5s^2, log2(nm)<=4s.
assert 2**16 > 2*16**3 and Q(3,16) < Q(1,2)  # ln 2 > 1/2
assert prod(Q(8,p-1) for p in (2,3,5,7)) < 125
assert Q(16,16**3) + Q(4,16**2) + Q(5,16) < Q(2,5)
print("Uniform cutoff: D <= 191")

# Independent exact check: use centered residues in the cubic trace ring,
# rather than uncentered residues in the sextic ring.
import sympy as sp
x = sp.Symbol("x")
groups = defaultdict(list)
coeff = {}
# For D<192 there are at most four distinct primes, so t<=5D.
for n in range(3,5*191+1):
    D = int(sp.totient(n))
    if 6 <= D <= 191:
        p = sp.Poly(sp.cyclotomic_poly(n,x,polys=True),x)
        h = tuple(map(int,p.all_coeffs()))
        assert len(h)==D+1 and h==h[::-1]
        coeff[n] = h[D//2:]
        groups[D].append(n)
groups = sorted((D,ns) for D,ns in groups.items() if len(ns)>1)
paircount = sum(len(ns)*(len(ns)-1)//2 for _,ns in groups)
print("Uniform finite check:",len(groups),"totients;",
      sum(len(ns) for _,ns in groups),"orders;",paircount,"pairs per sextic")

def det(A,B,C):
    return (A[0]*(B[1]*C[2]-B[2]*C[1])
            - B[0]*(A[1]*C[2]-A[2]*C[1])
            + C[0]*(A[1]*B[2]-A[2]*B[1]))

reps = [(0,-2,2),(0,-1,1),(1,-3,-4),(1,-1,1),(2,-1,-3)]
for tr0 in reps:
    for a,b,c in (tr0,(-tr0[0],tr0[1],-tr0[2])):
        def y_times(v):
            return (-c*v[2], v[0]-b*v[2], v[1]-a*v[2])
        cheb = [(2,0,0),(0,1,0)]
        for j in range(2,96):
            cheb.append(tuple(s-t for s,t in zip(y_times(cheb[-1]),cheb[-2])))
        norm_pass = [[],[]]
        hits = []
        for D,ns in groups:
            remainders = {}
            norms = {}
            for n in ns:
                h = coeff[n]
                v = tuple((h[0] if i==0 else 0)
                          +sum(h[j]*cheb[j][i] for j in range(1,len(h)))
                          for i in range(3))
                remainders[n] = v
                norms[n] = det(v,y_times(v),y_times(y_times(v)))
                assert norms[n] != 0
            for n,m in combinations(ns,2):
                odd = int(m==2*n and n%2==1)
                # The sextic resultant is the square of this signed cubic norm.
                if norms[n]==-norms[m] and (8 if odd else 1)%abs(norms[n])==0:
                    norm_pass[odd].append((D,n,m))
                if all(s==-t for s,t in zip(remainders[n],remainders[m])):
                    assert (D,n,m) in norm_pass[odd]
                    hits.append((D,n,m))
        print((a,b,c),"signed-norm survivors (count, largest (D,n,m)):",
              [(len(v),max(v,default=None)) for v in norm_pass],
              "exact opposite trace residues:",hits,flush=True)
```
