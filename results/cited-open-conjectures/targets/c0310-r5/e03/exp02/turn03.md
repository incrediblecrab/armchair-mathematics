```python
from math import comb, factorial, gcd, lcm, log, prod
from fractions import Fraction
from time import monotonic
import numpy as np

try:
    from flint import fmpz_mat
except ImportError:
    fmpz_mat = None

def mm(A, B):
    if fmpz_mat is None:
        return A @ B
    R = fmpz_mat(A.tolist()) * fmpz_mat(B.tolist())
    return np.array([[int(R[i,j]) for j in range(R.ncols())]
                     for i in range(R.nrows())], dtype=object)

def tr(A):
    return sum(A.diagonal())

def trprod(A, B):
    return sum(sum(x*y for x,y in zip(row,col)) for row,col in zip(A,B.T))

def run(N):
    J = [j+j*j//N for j in range(N)]
    D = N*(N-1)//2 + sum(J)
    d, nmax = D+N, N-1+J[-1]
    L = lcm(*range(1,nmax+1))
    # Row and column factorials cancel in M(t)/M(0). The resulting
    # constant matrix is H[i,j] = binom(i+J[j],i).
    idx = np.arange(N)[:,None] + np.array(J)
    H = np.array([[comb(i+x,i) for x in J] for i in range(N)], dtype=object)
    v = [prod(x-y for y in J if y!=x) for x in J]
    W = lcm(*map(abs,v))
    knots = [-1-m for m in range(N)]
    g = [prod(s-y for y in J) for s in knots]
    C = []
    for x,w in zip(J,v):
        # Values of W times the cardinal Lagrange polynomial for x.
        z = [(P//(s-x))*(W//w) for P,s in zip(g,knots)]
        row = []
        for i in range(N):
            row.append((-1 if i%2 else 1)*z[0])
            z = [b-a for a,b in zip(z,z[1:])]
        C.append(row)
    common = W
    for row in C:
        common = gcd(common,*row)
    W //= common
    C = np.array([[a//common for a in row] for row in C], dtype=object)
    # Forward differences at the negative knots express the cardinal
    # polynomial in the basis binom(x+i,i); thus C = W H^{-1}.
    if N <= 48:
        assert np.array_equal(mm(C,H),W*np.eye(N,dtype=object))

    f = []
    for n in range(nmax+1):
        a = [1,0,0,0,0]
        for h in range(1,n+1):
            z = (L//h)*(n+1-h)
            for k in range(min(4,h),0,-1):
                a[k] += z*a[k-1]
        f.append(a)
    f = np.array(f,dtype=object)
    def Hq(q):
        return H*f[:,q][idx]
    B1 = mm(C,Hq(1))
    B2 = mm(C,Hq(2))
    B3 = mm(C,Hq(3))
    T = mm(B1,B1)
    # u[q] = q [s^q] log(M(W L s)/M(0)).
    u = [0, tr(B1),
         2*W*tr(B2)-tr(T),
         3*W**2*tr(B3)-3*W*trprod(B1,B2)+trprod(T,B1),
         4*W**3*trprod(C,Hq(4))-4*W**2*trprod(B1,B3)
         -2*W**2*trprod(B2,B2)+4*W*trprod(T,B2)-trprod(T,T)]
    e = [1]
    for k in range(1,5):
        a = sum(u[j]*e[k-j] for j in range(1,k+1))
        z,r = divmod(a,k)
        assert r == 0
        e.append(z)
    c0 = prod(factorial(x) for x in J)*prod(
        x-y for j,x in enumerate(J) for y in J[:j])
    c = []
    for k in range(5):
        z,r = divmod(c0*e[k],(W*L)**k)
        assert r == 0
        c.append(z)
    if N == 3:
        assert c[2:4] == [1996,4081]
    for k in range(1,5):
        if c[k] < 0:
            import sys
            sys.set_int_max_str_digits(0)
            print("COUNTEREXAMPLE:",N,J,D,k,c[k],flush=True)
            return False
    R = [Fraction(e[k],(W*L*d)**k) for k in range(1,5)]
    Q = Fraction(sum(x*x for x in J)+(2*N+1)*sum(J)+N*(N+1)*(2*N+1)//3,d*(d+1))
    print("N,D",N,D,"all four positive",all(a>0 for a in c[1:]),
          "normalized k=1,2,3,4",[round(float(x)/log(d)**k,9) for k,x in enumerate(R,1)],
          "exact floor(10^9*c4/(c0*d^4))",10**9*R[3].numerator//R[3].denominator,
          "N*EQ",N*Q,"elapsed",round(monotonic()-start,1),flush=True)
    return True

start = monotonic()
print("matrix backend:", "FLINT" if fmpz_mat is not None else "Python integers",flush=True)
for N in (3,36,40,48,64,80,96,128,160,192):
    before = monotonic()
    if not run(N):
        break
    if monotonic()-start + 3*(monotonic()-before) > 230:
        break
```
