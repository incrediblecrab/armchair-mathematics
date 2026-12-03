```python
from fractions import Fraction as F
from math import factorial, comb
from sympy import bernoulli

# Test all linear combinations of the first 49 monomials at once.
# Under P the matrix T_ij = c_|i-j| is a moment Gram matrix,
# with c_0 = 2D(2) and c_n = [w^n]D((2+w)/(1-w)) for n > 0.
K, N, J = 48, 256, 128
B = 1 << 1408
def up(a,b): return -((-a)//b)
def box(x):
    x = F(x)*B
    return (x.numerator//x.denominator, up(x.numerator,x.denominator))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def neg(x): return (-x[1],-x[0])
def times(x,n): return (n*x[0],n*x[1]) if n>=0 else neg(times(x,-n))
def by(x,n): return (x[0]//n,up(x[1],n))
def mul(x,y):
    p = [a*b for a in x for b in y]
    return (min(p)//B,up(max(p),B))
def quo(x,y):
    assert y[0]>0
    return mul(x,(B**2//y[1],up(B**2,y[0])))
def widen(x,e): return (x[0]-e,x[1]+e)
def logred(a,b):
    assert b<=a<=2*b
    v = box(F(a-b,a+b))
    v2,h = mul(v,v),(0,0)
    for j in range(460):
        h = add(h,by(times(v,2),2*j+1))
        v = mul(v,v2)
    assert 18*B < 8*921*3**921
    return (h[0],h[1]+1)
l2 = logred(2,1)
def logint(n):
    k = n.bit_length()-1
    return add(times(l2,k),logred(n,1<<k))
def jet(n):
    v, a = neg(logint(n)), [box(F(1,n*n))]
    for j in range(1,K+2):
        a.append(by(mul(a[-1],v),j))
    return a
h = 2*J
bf = [0]
for j in range(1,J+1):
    b = bernoulli(2*j)
    bf.append(F(int(b.p),int(b.q)*factorial(2*j)))
q = [box(N*(-1)**k) for k in range(K+2)]
q[0] = add(q[0],box(F(1,2)))
p = [box(1)]+[(0,0)]*(K+1)
for l in range(1,h):
    p = [by(add(times(x,l+1),p[k-1] if k else (0,0)),N) for k,x in enumerate(p)]
    if l%2:
        c = box(bf[(l+1)//2])
        q = [add(x,mul(c,y)) for x,y in zip(q,p)]
z = [(0,0)]*(K+2)
for n in range(1,N):
    z = [add(x,y) for x,y in zip(z,jet(n))]
a = jet(N)
err = box(F(4*factorial(h+2),2*h*(6*N)**h))[1]
for k in range(len(z)):
    for i in range(k+1):
        z[k] = add(z[k],mul(q[i],a[k-i]))
    z[k] = widen(z[k],err)
def zint(s):
    v = (0,0)
    for n in range(1,N): v = add(v,box(F(1,n**s)))
    c = F(N,s-1)+F(1,2)
    for j in range(1,J+1):
        l = 2*j-1
        c += bf[j]*F(factorial(s+l-1),factorial(s-1)*N**l)
    e = F(4*factorial(s+h-1),factorial(s-1)*(s+h-1)*6**h*N**(s+h-1))
    return widen(add(v,box(c/N**s)),box(e)[1])
u = []
for k in range(K+1):
    x = times(z[k+1],k+1)
    for j in range(1,k+1):
        x = add(x,neg(mul(z[j],u[k-j])))
    u.append(quo(x,z[0]))

# Euler-Maclaurin for H_(N-1) - log N at infinity.
# The periodic Bernoulli integral has modulus <= 4*(h-1)!/(6N)^h.
g = F(1,2*N) + sum(F(1,n) for n in range(1,N))
g += sum(bf[j]*factorial(2*j-1)/N**(2*j) for j in range(1,J+1))
gam = widen(add(box(g),neg(logint(N))),box(F(4*factorial(h-1),(6*N)**h))[1])
# log(pi) = (3 log 2 + log(6*zeta(2)/8))/2.
lp = by(add(times(l2,3),(logred(6*z[0][0],8*B)[0],logred(6*z[0][1],8*B)[1])),2)
c = [add(add(box(3),times(u[0],2)),neg(add(gam,lp)))]
d = [None]
for k in range(1,K+1):
    m = 2**(k+1)
    d.append(add(u[k],add(box((-1)**k*(1+F(1,m))),
                           by(times(zint(k+1),(-1)**(k+1)),m))))
for n in range(1,K+1):
    x = (0,0)
    for k in range(1,n+1): x = add(x,times(d[k],3**k*comb(n-1,k-1)))
    c.append(x)
print('2D(2) enclosure / 10^16:',c[0][0]*10**16//B,up(c[0][1]*10**16,B))

# Integer Toeplitz comparators (M-EI)/S <= T <= (M+EI)/S.
S = 1<<896
L = [x*S//B for x,y in c]
U = [up(y*S,B) for x,y in c]
M = [(a+b)//2 for a,b in zip(L,U)]
E = 2*sum(max(m-a,b-m) for a,b,m in zip(L,U,M))
print('operator norm of midpoint error < 2^',E.bit_length()-896,sep='')

def floorlog(a,b):
    j = a.bit_length()-b.bit_length()
    if (a < (b<<j) if j>=0 else (a<<(-j)) < b): j-=1
    return j
def gram(diag):
    t = [diag]+M[1:]
    # D=det(T_n), H=det(T_(n+1)), f=D times its nth monic
    # orthogonal polynomial. All quantities below use the integer matrix.
    D,H,f = 1,t[0],[1]
    trace_upper,big = 0,None
    for n in range(K+1):
        assert H>0, ('nonpositive leading principal minor',n+1)
        # Reciprocal squared norm of the orthogonal polynomial times its
        # Euclidean coefficient norm squared, at the physical scale.
        j = floorlog(S*sum(x*x for x in f),D*H)
        trace_upper += F(2)**(j+1)
        big = j if big is None else max(big,j)
        if n==K: break
        R = sum(x*y for x,y in zip(f,t[1:n+2]))
        a,r = divmod(H*H-R*R,D)
        assert r==0
        newf = []
        for x,y in zip([0]+f,list(reversed(f))+[0]):
            v,r = divmod(H*x-R*y,D)
            assert r==0
            newf.append(v)
        D,H,f = H,a,newf
    # The inverse Gram matrix is a sum of rank-one matrices from the
    # normalized orthogonal polynomials. Its norm is between the largest
    # summand norm and the trace.
    return floorlog(trace_upper.numerator,trace_upper.denominator)+1,big

lo,_ = gram(M[0]-E)
_,hi = gram(M[0]+E)
print('49x49 Toeplitz test: strictly positive definite')
print('smallest eigenvalue between 2^(-%d) and 2^(-%d)'%(lo,hi))
```
