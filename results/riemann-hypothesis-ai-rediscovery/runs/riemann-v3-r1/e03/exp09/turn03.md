```python
import math
from fractions import Fraction
import numpy as np
from mpmath import iv
from sympy import primerange

# Enclose the whole residue matrix, not just its individual diagonal tests.
iv.dps = 35
I = iv.mpf
N, M = 192, 8192
inf = np.inf
def down(x): return np.nextafter(x, -inf)
def up(x): return np.nextafter(x, inf)
def endpoints(x): return down(float(x.a)), up(float(x.b))
def pos(x):
    if x < 0: return I(0)
    if x > 0: return x
    return (x + abs(x))/2
def spline(x):
    v = 20*abs(x)
    if v > 2: return I(0), I(0)
    a, b = pos(2-v), pos(1-v)
    return (a**3-4*b**3)/120, 20*(a-4*b)

ratios = sorted({Fraction(i,j) for i in range(1,N+1) for j in range(1,i+1)})
idx = {q:i for i,q in enumerate(ratios)}
xs = [iv.ln(I(q.numerator)/q.denominator) for q in ratios]
ds = [abs(x-I(k)/20) for x in xs for k in range(-2,3)]
rr = np.array([endpoints(iv.exp(-2*d)) for d in ds])
rl, ru = np.maximum(0,rr[:,0]), np.minimum(1,rr[:,1])
lo, hi = np.zeros(len(ds)), np.zeros(len(ds))
for n in reversed(range(M)):
    al, au = endpoints(I(16)/(4*n+1)**4)
    lo = down(down(lo*rl)+al)
    hi = up(up(hi*ru)+au)
# Integral comparison bounds the unevaluated tail of each positive series.
lam = 2*M+I(1)/2
tail = lam**-4 + lam**-3/6
s4 = [iv.exp(-d/2)*(I([float(l),float(h)]) +
       I([0,1])*tail*iv.exp(-2*M*d)) for d,l,h in zip(ds,lo,hi)]
J = 32768
lamJ = 2*J+I(1)/2
s3 = sum(I(8)/(4*n+1)**3 for n in range(J)) + lamJ**-2/4 + I([0,1])*lamJ**-3
C = -iv.euler - iv.pi/2 - 3*iv.ln(2) - iv.ln(iv.pi)
assert iv.exp(I(1)/10)*N < 256
pp = []
for p in primerange(2,257):
    m = p
    while m <= 256:
        t = iv.ln(m)
        pp.append((t-I(1)/10,t+I(1)/10,t,iv.ln(p)/iv.sqrt(m)))
        m *= p
def kernel(j,x):
    b,b2 = spline(x)
    A = C*b - 2*s3*b2 - 400*sum(c*s4[5*j+k] for k,c in enumerate([1,-4,6,-4,1]))
    Q = -sum(w*spline(x-t)[0] for l,h,t,w in pp if not (x<l or x>h))
    return A,Q
H = [kernel(j,x) for j,x in enumerate(xs)]
v = [I(1)/k for k in range(2,N+1)]
w = [-1/iv.sqrt(k) for k in range(2,N+1)]
def restrict(h,i,j):
    return (v[i]*v[j]*h[idx[Fraction(1)]] + v[i]*w[j]*h[idx[Fraction(j+2)]] +
            w[i]*v[j]*h[idx[Fraction(i+2)]] + w[i]*w[j]*h[idx[Fraction(i+2,j+2)]])
A,Q = zip(*H)
print("seed arch and prime:",restrict(A,0,0),restrict(Q,0,0))
h = [a+q for a,q in H]
S = 2**44
D = S*S
L,U = (np.empty((N-1,N-1),dtype=object) for _ in range(2))
for i in range(N-1):
    for j in range(i+1):
        a,b = endpoints(restrict(h,i,j))
        L[i,j]=L[j,i]=math.floor(a*D)
        U[i,j]=U[j,i]=math.ceil(b*D)
mid = (L+U).astype(float)/(2.0*D)
# Floating linear algebra only proposes witnesses. Check both using integers.
shift = 4.82e-8
F = np.rint(S*np.linalg.cholesky(mid-shift*np.eye(N-1))).astype('int64').astype(object)
B = F@F.T
off = np.maximum(np.abs(L-B),np.abs(U-B))
np.fill_diagonal(off,0)
lower = min((L-B).diagonal()-off.sum(axis=1))
p = np.rint(2**30*np.linalg.eigh(mid)[1][:,0]).astype('int64').astype(object)
pprod = np.outer(p,p)
numer = np.maximum(pprod*L,pprod*U).sum()
denom = D*(p@p)
print("certified floor(1e12*lower), ceil(1e12*upper) for minimum eigenvalue:",
      (lower*10**12)//D, -((-numer*10**12)//denom))
assert lower > 0
```
