```python
from fractions import Fraction
import sympy as sp

q = sp.symbols("q")
P = lambda x: sp.Poly(x, q, domain=sp.ZZ)
A = P(q**15)
B = P(q**6*(4*q**8+7*q**7+8*q**6+10*q**5+8*q**4+7*q**3+4*q**2+3*q+1))
C = P(q**3*(q+1)**2*(3*q**8+2*q**7+6*q**6+5*q**5+7*q**4+4*q**3+4*q**2+2*q+1))
a = P(q**10)
b = P(q**4*(3*q**5+5*q**4+5*q**3+5*q**2+2*q+2))
c = P(q**2*(q+1)**2*(q**2+1)**2)
d = P(q**6)
e = P(q**2*(q+1)*(2*q**2+q+1))
D = P((q-1)**4)
Q = P(q)

# h(k)=Delta(q*k,k)=L*k^2-2*N*k+const is a lower envelope:
# Delta(m,ell)>=h(m/q), since partial_ell Delta<0 on the triangle.
j, k, i = Q*b+d, Q*c+e, Q*a
L = j*j-4*i*k
N = B*j-2*(A*k+C*i)
for name, p in (("fixed-row curvature",b*b-4*a*c),
                ("envelope curvature",L),("envelope half-slope at 0, negated",N)):
    v = p.shift(2).all_coeffs()
    print(name, "degree/min shifted coefficient:", p.degree(), min(v))
    assert min(v)>0

# Locate the transition from a corner to an interior continuous minimum.
T = N-L*D
n = 2
while T.eval(n)>=0:
    n += 1
assert min((-T).shift(n).all_coeffs())>0
print("N-LD nonnegative for integers 2 through",n-1,
      "and negative for every real q >=",n)
print("transition signs:", [(s,sp.sign(T.eval(s))) for s in (n-1,n)])

def nearest(num, den, hi):
    return min(hi,max(0,(2*num+den)//(2*den)))

def solve(Q):
    A0,B0,C0,a0,b0,c0,d0,e0,V,U,J = (
        int(p.eval(Q)) for p in (A,B,C,a,b,c,d,e,D,N,L))
    def disc(m,l):
        return (B0-b0*m-d0*l)**2-4*(A0-a0*m)*(C0-c0*m-e0*l)
    # The nearest integer to the envelope vertex is already feasible at
    # m=q*ell. Any improving m/q is therefore in the same unit interval
    # bracketing the clamped vertex. Only one partial row and its next
    # full-line endpoint need checking, independently of field size.
    z = min(Fraction(V),max(Fraction(0),Fraction(U,J)))
    row = int(z)
    if row==V:
        return disc(Q*V,V),Q*V,V
    X,Y,W = A0-a0*Q*row,B0-b0*Q*row-d0*row,C0-c0*Q*row-e0*row
    s = nearest(Y*b0-2*(X*c0+W*a0), b0*b0-4*a0*c0, Q-1)
    return min((disc(m,l),m,l) for m,l in
               ((Q*row+s,row),(Q*(row+1),row+1)))

# Compare the constant-size minimizer with an independent all-residues
# minimization, including integer q that are not field sizes.
for Q0 in range(2,257):
    A0,B0,C0,a0,b0,c0,d0,e0,V,U,J = (
        int(p.eval(Q0)) for p in (A,B,C,a,b,c,d,e,D,N,L))
    best = None
    for s in range(Q0):
        X,Y,W = A0-s*a0,B0-s*b0,C0-s*c0
        j,k,i = Q0*b0+d0,Q0*c0+e0,Q0*a0
        l = nearest(Y*j-2*(X*k+W*i),J,V-int(s!=0))
        m = Q0*l+s
        val = ((Y-j*l)**2-4*(X-i*l)*(W-k*l),m,l)
        if best is None or val<best:
            best=val
    assert solve(Q0)[0]==best[0]
print("Exact minimizers agree for every integer q=2,...,256.")
for Q0 in (19,23,29,31,2**20,2**100):
    delta,m,l = solve(Q0)
    assert delta>0
    if Q0<=31:
        print("q, min Delta, m, ell, partially deleted remainder:",Q0,delta,m,l,m%Q0)
    else:
        print("q=2^"+str(Q0.bit_length()-1),
              "min Delta/q^28 in rational interval with denominator 10^9:",
              (delta*10**9//Q0**28,delta*10**9//Q0**28+1),
              "m/q^5 in same units:",(m*10**9//Q0**5,m*10**9//Q0**5+1))
```
