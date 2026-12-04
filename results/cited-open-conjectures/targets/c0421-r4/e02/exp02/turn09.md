```python
from math import gcd
from fractions import Fraction
import sympy as s

# Test whether a four-consecutive-rank window can ever cover all m
# nonresidues. A large abstract Frobenius maximum need not be attainable
# at a prime small enough for this. Include primes of bad reduction.
x = s.symbols("x")
X = s.Poly(x, x, domain=s.QQ)
one, zero = X**0, 0*X
u = one-X**2

# Window n-1,...,n+2. With P=P_n, v=(1-x^2)P', take
# H=n(n+1)^2(n+2)*product(P_r). Its four linear factors in (P,v)
# follow from the Legendre recurrence. On the basis P^(4-k)*v^k,
# delta=(1-x^2)d/dx has connection coefficients 4-k and -k*n(n+1)*u.
def rows(n):
    v = [one]
    for A,B in [(n*X,one), (one,zero), ((n+1)*X,-one),
                ((2*n+3)*(n+1)*X**2-(n+1)**2*one, -(2*n+3)*X)]:
        v = [(v[k]*A if k<len(v) else zero)+(v[k-1]*B if k else zero)
             for k in range(len(v)+1)]
    out = [v]
    for i in range(5):
        v = [u*v[k].diff() + ((5-k)*v[k-1] if k else zero)
             - ((k+1)*n*(n+1)*u*v[k+1] if k<4 else zero) for k in range(5)]
        out.append(v)
    return out

# In row i, column k, deg <=4+i-k (true for the four displayed factors
# and preserved by the connection). Thus the signed row-deletion minors
# A_i have deg <=25-i, and D=sum A_i*delta^i annihilates H.
# At x=1 the connection is strictly upper triangular with superdiagonal
# 4,3,2,1. Hence A_0(1)=...=A_4(1)=0 and
# A_5(1)=-(1*4*12*24*24)*[n(n+1)^2(n+2)]^5, a unit for p>3 in range.
def annihilator(n):
    mat = rows(n)
    samples = [[] for _ in range(6)]
    for t in range(26):
        V = s.Matrix([[f.eval(t) for f in row] for row in mat])
        for i in range(6):
            sub = V.extract([k for k in range(6) if k != i], range(5))
            samples[i].append((-1)**i * sub.det(method="domain-ge"))
    A = []
    for i, vals in enumerate(samples):
        f, choose = zero, one
        for k in range(26):
            f += vals[0]*choose
            vals = [b-a for a,b in zip(vals, vals[1:])]
            choose = (choose*(X-k)).mul_ground(s.Rational(1,k+1))
        assert f.degree() <= 25-i
        A.append(f)
    assert all(sum((f*row[k] for f,row in zip(A,mat)),zero).is_zero for k in range(5))
    h = n*(n+1)**2*(n+2)
    assert [f.eval(1) for f in A] == [0]*5+[-4*12*24*24*h**5]
    return A

# If coverage is full then H=(1+x^(p-1))*L. Write a=m-(n+2)>=0.
# deg L=p-7-4a. Since delta(x^p)=0, D(L)=-x^p*D(L/x).
# The left has degree <=p+18-4a; the right has order >=p-6.
# For a>=7, both vanish. But L-L/x has a simple zero at 1 since
# L(1)=H(1)/2!=0, and D cannot annihilate it by the displayed A_i(1).
#
# For the seven remaining offsets, D(L/x) has degree <=18-4a<=18.
# H/x-L/x=x^(p-2)*L, so D(H/x) and D(L/x) agree below degree p-7.
# Test the resulting necessary zero coefficients at degrees 19,...,42
# over Q, using n=-5/2-a mod p and each possible parity of the actual n.
K = 42
length = K+7
def series(r, parity):
    z = [Fraction(0)]*length
    z[parity] = Fraction(1)
    for k in range(parity,length-2,2):
        z[k+2] = z[k]*(k*(k+1)-r*(r+1))/((k+1)*(k+2))
    return z

def truncated_product(a,b):
    v = [Fraction(0)]*length
    for i,ai in enumerate(a):
        if ai:
            for j,bj in enumerate(b[:length-i]):
                if bj:
                    v[i+j] += ai*bj
    return v

def obstruction(A,n,parity):
    # Normalize each P_r at 0 by its nonzero constant or linear term.
    # These scalars are units for r<=m by the Legendre coefficient formula.
    h = [Fraction(1)]+[Fraction(0)]*(length-1)
    for j in (-1,0,1,2):
        h = truncated_product(h,series(n+j,(parity+j)%2))
    v = {i-1:c for i,c in enumerate(h) if c}
    result = {k:Fraction(0) for k in range(19,K+1)}
    for f in A:
        for (e,),b in f.terms():
            b = Fraction(int(b.p),int(b.q))
            for k in result:
                if k-e in v:
                    result[k] += b*v[k-e]
        w = {}
        for e,c in v.items():
            w[e-1] = w.get(e-1,0)+e*c
            w[e+1] = w.get(e+1,0)-e*c
        v = w
    g = 0
    for c in result.values():
        g = gcd(g,abs(c.numerator))
        assert all(q<=257 for q in s.factorint(c.denominator))
    assert g
    for q in s.primerange(2,258):
        while g%q==0:
            g //= q
    return g, next(k for k,c in result.items() if c)

residual = []
for a in range(7):
    n = Fraction(-5-2*a,2)
    A = annihilator(s.Rational(n.numerator,n.denominator))
    checks = [obstruction(A,n,parity) for parity in (0,1)]
    print("offset, (common numerator factor after stripping primes <=257,"
          " first nonzero coefficient degree) for even/odd center:",a,checks,flush=True)
    residual.extend(g for g,k in checks if g!=1)

pairs = 0
best = Fraction(-1)
ties = []
for pp in s.primerange(3,258):
    p = int(pp)
    m = (p-1)//2
    hits = [set() for _ in range(m+1)]
    ns = [c for c in range(1,p) if pow(c,m,p)==p-1]
    for c in ns:
        z = b = 1
        for r in range(2,m+1):
            z,b = b, ((2*r-1)*(1 if r%2 else c)*b-(r-1)**2*z)%p
            if b==0:
                hits[r].add(c)
    for j in range(m-2):
        pairs += 1
        U = set.union(*hits[j:j+4])
        if len(U)==m:
            print("COUNTEREXAMPLE p, window start, (c,zero rank):",
                  p,j,[(c,next(r for r in range(j,j+4) if c in hits[r])) for c in ns])
            raise SystemExit
        ratio = Fraction(len(U),m)
        if ratio>best:
            best,ties=ratio,[]
        if ratio==best:
            ties.append((p,j,len(U),m))
print("small-prime admissible quadruples checked, maximum fraction, ties:",pairs,best,ties)
print("remaining large-prime common factors:",residual,
      "uniform four-rank exclusion certified:",not residual)
```
