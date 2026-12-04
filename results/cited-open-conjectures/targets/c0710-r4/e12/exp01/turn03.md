```python
from math import prod

p, M = 19, 19**3
S = (0, 1, 12, 22, 51, 53)
L = prod(S[1:])
E = tuple(-L//s for s in S[1:])

def mul(a,b):
    c = [0]*max(0,len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return [v%M for v in c]

F = [1]
for e in E:
    F = mul(F,[-e,1])

# A-BY vanishes to order n at (0,L^2), with pole order n+2 at infinity.
# Its two residual zeros, reflected in Y, represent nD. This computes each
# multiple directly without requiring good intermediate doubling charts.
Y = [L**2 % M]
for i in range(1,63):
    f = F[i] if i<len(F) else 0
    Y.append((f-sum(Y[j]*Y[i-j] for j in range(1,i)))
             *pow(2*Y[0],-1,M)%M)

def linear(rows):
    n = len(rows)
    for j in range(n):
        k = next(k for k in range(j,n) if rows[k][j]%p)
        rows[k],rows[j] = rows[j],rows[k]
        inv = pow(rows[j][j],-1,M)
        rows[j] = [v*inv%M for v in rows[j]]
        for k,r in enumerate(rows):
            if k!=j and r[j]:
                c = r[j]
                rows[k] = [(v-c*w)%M for v,w in zip(r,rows[j])]
    return [r[-1] for r in rows]

def reduce_u(a,u):
    a = list(a)+[0,0]
    for i in range(len(a)-1,1,-1):
        a[i-1] -= a[i]*u[1]
        a[i-2] -= a[i]*u[0]
    return (a[0]%M,a[1]%M)

def multiple(n):
    assert n%2==0
    da,db = (n+2)//2,(n-3)//2
    # A monic, since n+2 is even. db=floor((n+2-5)/2).
    rows = [[int(i==j) for j in range(da)] +
            [-Y[i-j] if i>=j else 0 for j in range(db+1)] +
            [-int(i==da)] for i in range(n)]
    coeff = linear(rows)
    A,B = coeff[:da]+[1],coeff[da:]
    a2,b2f = mul(A,A),mul(mul(B,B),F)
    N = [(a2[i]-(b2f[i] if i<len(b2f) else 0))%M for i in range(len(a2))]
    assert N[:n]==[0]*n and N[-1]==1 and len(N)==n+3
    u = tuple(N[n:])
    b,c = reduce_u(B,u),reduce_u([0]+B,u)
    a = reduce_u(A,u)
    w = pow(b[0]*c[1]-b[1]*c[0],-1,M)
    v = (w*(-c[1]*a[0]+c[0]*a[1])%M,w*(b[1]*a[0]-b[0]*a[1])%M)
    assert reduce_u(mul(v,v),u)==reduce_u(F,u)
    return u,v

U,V = multiple(4)
T,W = multiple(62)
print("independent 4D,62D:",(U,V),(T,W))
assert all((a-b)%p==0 for a,b in zip(U+V,T+W))
assert (U[1]**2-4*U[0])%p

# Work in the etale algebra with alpha^2+U[1]*alpha+U[0]=0.
alpha = (0,1)
def add(a,b):
    return tuple((v+w)%M for v,w in zip(a,b))
def sc(k,a):
    return tuple(k*v%M for v in a)
def times(a,b):
    return reduce_u(mul(a,b),U)
def inv(a):
    conjugate = ((a[0]-U[1]*a[1])%M,-a[1]%M)
    norm,z = times(a,conjugate)
    assert not z
    return sc(pow(norm,-1,M),conjugate)
def ev(f,a):
    v = (0,0)
    for c in reversed(f):
        v = add((c,0),times(a,v))
    return v
def tr(a):
    return (2*a[0]-U[1]*a[1])%M

beta = alpha
for _ in range(2):
    beta = add(beta,sc(-1,times(ev(T,beta),inv(ev([T[1],2],beta)))))
assert ev(T,beta)==(0,0) and all(z%p==0 for z in add(ev(W,beta),sc(-1,V)))
delta = add(beta,sc(-1,alpha))
assert all(z%p==0 for z in delta)
z = inv(V)
d2 = times(delta,delta)
fp = ev([i*F[i] for i in range(1,len(F))],alpha)
# Integrate the constant and linear Taylor terms; degree k-1 contributes
# valuation at least k-v_19(k), hence >=3 for every k>=3.
i0 = add(times(delta,z),sc(-pow(4,-1,M),times(times(fp,d2),times(z,times(z,z)))))
i1 = add(times(alpha,i0),sc(pow(2,-1,M),times(d2,z)))
I,J = tr(i0),tr(i1)
assert I%p==J%p==0 and (J//p)%p
u = -L*(I//p)*pow(J//p,-1,p*p)%(p*p)
print("integrals mod 6859:",I,J,"normalized mod 19:",I//p%p,J//p%p,
      "u mod 361:",u)
print("first order displacement / (19Y) mod 19:",
      tuple(v//p%p for v in times(delta,z)))

xb = -53
derivative = prod(xb+s for s in S if s!=53)
print("branch x+u, f'(x), coefficient of dy mod 19:",
      (xb+u)%p,derivative%p,2*(xb+u)*pow(derivative,-1,p)%p)
print("infinity coefficients in t=1/x, y*t^3=+1,-1:",-1,1)
```
