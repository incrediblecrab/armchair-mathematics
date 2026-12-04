```python
from fractions import Fraction as Q
from math import factorial, prod
from sympy import bernoulli

# Outward-rounded intervals [lo,hi]/D, all operations using integers.
D = 1 << 640
Z = (0, 0)
def ceildiv(x, y): return -((-x)//y)
def rat(x):
    x = Q(x)
    return (D*x.numerator//x.denominator, ceildiv(D*x.numerator,x.denominator))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[1],x[1]-y[0])
def scale(x,q):
    q = Q(q)
    a,b = sorted((x[0]*q.numerator,x[1]*q.numerator))
    return (a//q.denominator,ceildiv(b,q.denominator))
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//D,ceildiv(max(p),D))
def uncertainty(q):
    u = rat(q)[1]
    return (-u,u)
def show(x, digits=14):
    d = 10**digits
    return (x[0]*d//D,ceildiv(x[1]*d,D),digits)

# log u = 2 atanh((u-1)/(u+1)); include an explicit geometric tail.
def log_small(u):
    v = (u-1)/(u+1)
    vv = v*v
    term, total = v, Q(0)
    for k in range(180):
        total += 2*term/(2*k+1)
        term *= vv
    return (rat(total)[0],rat(total+2*term/(361*(1-vv)))[1])
log2 = log_small(Q(2))
def log_nat(n):
    k = n.bit_length()-1
    return add(scale(log2,k),log_small(Q(n,2**k)))

N,L,p = 256,64,10
# E_n = exp(-log(n) w/(1-w)); (1-w)^2 E'_n = -log(n) E_n.
def ecoef(n):
    t = log_nat(n)
    a = [rat(1)]
    for k in range(1,N+1):
        prev2 = a[k-2] if k>=2 else Z
        a.append(scale(sub(mul(sub(rat(2*k-2),t),a[-1]),scale(prev2,k-2)),Q(1,k)))
    return a

# Euler-Maclaurin for w*zeta(s), s=1/(1-w), including the removable value at w=0.
# H = (1-w)E_L + w*(sum_{n<L} E_n/n + E_L/(2L)
#        + sum_{j=1}^p B_{2j} L^{-2j} E_L (s)_{2j-1}/(2j)!).
V = ecoef(L)
T = [scale(x,Q(1,2*L)) for x in V]
for n in range(1,L):
    T = [add(x,scale(y,Q(1,n))) for x,y in zip(T,ecoef(n))]
A = V
for k in range(1,2*p):
    prefix, U = Z, []
    for x in A:
        prefix = add(prefix,x)
        U.append(add(prefix,scale(x,k-1)))
    A = U
    if k%2:
        t = bernoulli(k+1)
        q = Q(int(t.p),int(t.q)*factorial(k+1)*L**(k+1))
        T = [add(x,scale(y,q)) for x,y in zip(T,A)]
H = [V[0]]+[add(sub(V[k],V[k-1]),T[k-1]) for k in range(1,N+1)]

# On |w|=19/20: |s|<=20, Re(s)>0.
# max|B_{2p}({x})|/(2p)! <= 4/6^{2p} by its Fourier series.
# Integral from L to infinity of x^(-Re(s)-2p) <= L^(1-2p)/(2p-1).
R0 = Q(19,20)
err = Q(4*prod(20+j for j in range(2*p)),6**(2*p)*(2*p-1)*L**(2*p-1))
def radial(r):
    return [Z]+[add(scale(H[k],r**k),uncertainty(err*(r/R0)**k))
                for k in range(1,N+1)]

# Independent tail bound from F-1 = -w*s*integral_1^infty {x}x^(-s-1) dx.
# |s|/Re(s) = |1-w|/(1-Re(w)) <= (1-R^2)^(-1/2) on |w|=R.
R = Q(99,100)
M = 8
assert R**2 < M*M*(1-R**2)
r = Q(9,10)
u = radial(r)
v = [Z]  # coefficients of the radial logarithm germ, not a sampled logarithm
for n in range(1,5):
    x = Z
    for j in range(1,n):
        x = add(x,scale(mul(v[j],u[n-j]),j))
    v.append(sub(u[n],scale(x,Q(1,n))))
def entry(k):
    x = sub(u[k],v[k])
    for j in range(1,N-k+1):
        x = add(x,mul(u[j],u[j+k]))
    t = r/R
    tail = M*M*t**(2*(N-k+1)+k)/(1-t*t)
    return add(x,uncertainty(tail))
d,a,b,c = map(entry,[0,1,3,4])
d3 = mul(d,mul(d,d))
det = sub(add(d3,scale(mul(a,mul(b,c)),2)),
          mul(d,add(mul(a,a),add(mul(b,b),mul(c,c)))))
assert d3[0]>0
idet = (D*D//d3[1],ceildiv(D*D,d3[0]))
print("Certified intervals (lo,hi,decimal places), lags 0,1,3,4:",
      list(map(show,[d,a,b,c])))
print("Certified normalized determinant:",show(mul(det,idet)))

# If this l^1 bound is <1, F has no zero throughout the closed disk:
# every radial Toeplitz test there passes, for every zero-free preconditioner.
for r in map(Q,["0.90","0.93","0.94","0.95","0.96","0.97"]):
    f = radial(r)
    head = Q(sum(max(abs(l),abs(h)) for l,h in f),D)
    tail = M*(r/R)**(N+1)/(1-r/R)
    print("radius",r,"upper bound on sup |F-1|, rounded UP in millionths:",
          ceildiv((head+tail).numerator*10**6,(head+tail).denominator))
```
