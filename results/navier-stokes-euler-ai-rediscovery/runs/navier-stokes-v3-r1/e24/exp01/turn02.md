```python
from math import comb
from sympy import QQ
from sympy.polys.rings import ring

# Reflection-symmetric branch of the turn-1 ellipse. The free real harmonic
# coefficient a[m] is exactly [x^m]P_m, i.e. the Cauchy datum on y=0.
R, u = ring("u", QQ)
P = {2: [QQ(1,4), QQ(1)]}
ray = {2: R.one}

def install(m, a):
    row = [a]
    for j in range((m//2)):
        i = m-2-2*j
        rhs = QQ(-5) if (m,j)==(3,0) else QQ(0)
        if j < len(P[m-1]):
            rhs -= 2*(i+1)*i*P[m-1][j]
        if m-2 in P and j < len(P[m-2]):
            rhs -= 25*P[m-2][j]
        row.append((rhs-(i+2)*(i+1)*row[-1])/((2*j+2)*(2*j+1)))
    P[m] = row
    ray[m] = sum((v*(2*u)**(m-2*j)*(1-u*u)**j for j,v in enumerate(row)), R.zero)

def avg(poly):
    return sum((v*QQ(comb(i,i//2),2**i) for (i,),v in poly.items() if i%2==0), QQ(0))

def inverse_power(n, d):
    # Coefficients of (1+sum P_{j+2}(2u,sin(theta))*r^j)^(-n).
    h = [R.one]
    for k in range(1,d+1):
        h.append(-sum((((n-1)*j+k)*ray[j+2]*h[k-j]
                       for j in range(1,k+1)), R.zero)*QQ(1,k))
    return h

def constraints(n):
    d = 2*n-2
    h = inverse_power(n,d)
    # Lagrange inversion, after multiplying both coefficient equations by n.
    return avg(sum(((-4*u)**j*h[d-j] for j in range(1,d+1)), R.zero))-5**(n-1), avg(h[d])

for n in range(2,13):
    m = 2*n-1
    install(m, QQ(0))
    install(m+1, QQ(0))
    w, _ = constraints(n)
    odd_mean = 2*comb(2*n-1,n)*QQ(3,4)**(n-1)
    a = -w/(2*n*odd_mean)
    install(m,a)
    install(m+1,QQ(0))
    w, e = constraints(n)
    assert w == 0
    even_mean = comb(2*n,n)*QQ(3,4)**n
    b = e/(n*even_mean)
    install(m+1,b)
    assert constraints(n) == (0,0)
    if n <= 3:
        print("orders",m,m+1,"exact Cauchy coefficients",a,b)
    else:
        print("orders",m,m+1,"signs", (a>0)-(a<0),(b>0)-(b<0),
              "absolute coefficient roots",
              round(float(abs(a))**(1/m),4), round(float(abs(b))**(1/(m+1)),4))
```
