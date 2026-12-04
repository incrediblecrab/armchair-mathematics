```python
from sympy import symbols, Rational as Q, expand, binomial, Poly

x, y, c = symbols("x y c")

def product(a, b, d):
    return [expand(sum(a[i]*b[k-i] for i in range(k+1))) for k in range(d+1)]

def compose(coeff, p, d):
    a = [0]*(d+1)
    for v in reversed(coeff):
        a = product(a, p, d)
        a[0] += v
    return a

# R=M=1, pattern speed 1/2, j/k=-1/2. Impose psi(x,0)=x^2/2,
# psi_y(x,0)=0 with x=r-1. Solve Delta*psi=(r^2/2-L)L' by degree.
def stream(L, n):
    d = 2*n
    p = [0, 0, (x*x+y*y)/2] + [0]*d
    for m in range(1, d+1):
        a = compose(L, p, m)
        b = compose([k*L[k] for k in range(1,len(L))], p, m)
        rhs = product([([Q(1,2), x, x*x/2]+[0]*m)[i]-a[i]
                       for i in range(m+1)], b, m)[m]
        rhs += sum((-x)**(m+1-i)*p[i].diff(x) for i in range(2,m+2))
        rhs = Poly(rhs, x, y)
        last = 0
        for j in range(m//2+1):
            k = m-2*j
            last = (rhs.coeff_monomial(x**k*y**(2*j)) -
                    (k+2)*(k+1)*last)/((2*j+2)*(2*j+1))
            p[m+2] += last*x**k*y**(2*j+2)
    return p

def mean(poly):
    return sum(a*binomial(k,k//2)/2**k for (k,),a in Poly(poly,c).terms()
               if k%2 == 0)

def twist(L,n):
    p = stream(L,n)
    # e=sqrt(2 psi)=d sqrt(F(d,c)), d=physical polar radius.
    F = [expand(2*p[i+2].subs({x:c,y**2:1-c**2}, simultaneous=True))
         for i in range(2*n+1)]
    assert F[0] == 1
    F[0] = 0
    T, H = [], []
    for j in range(n+1):
        m = 2*j
        a = compose([binomial(-j-1,i) for i in range(m+1)], F, m)
        # Lagrange inversion for the derivative of weighted sublevel area:
        # weights r and 1/r give T/(2pi) and H/(2pi).
        T.append(2**j*mean(a[m] + (c*a[m-1] if m else 0)))
        H.append(2**j*mean(sum((-c)**i*a[m-i] for i in range(m+1))))
    return T[n]/2-sum(L[i]*H[n-i] for i in range(min(n,len(L)-1)+1))

L = [1,-4]
for n in range(1,4):
    intercept = twist(L+[0], n)
    slope = twist(L+[1], n)-intercept
    L.append(-intercept/slope)
    print("order", n, "twist coefficient =", intercept, "+", slope,
          "* L_coeff;", "cancel with", L[-1])
print("angular momentum coefficients in psi:", L)
```
