```python
from math import prod

p, M = 19, 19**3
S = (0, 1, 12, 22, 51, 53)
L = prod(S[1:])
E = tuple(-L//s for s in S[1:])

# Ascending polynomial coefficients in Z/(19^3); only unit divisions.
def poly(a):
    a = [c % M for c in a]
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b):
    return poly((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                for i in range(max(len(a),len(b))))

def scale(a,c):
    return poly(x*c for x in a)

def sub(a,b):
    return add(a,scale(b,-1))

def mul(a,b):
    z = [0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    return poly(z)

def qr(a,b):
    assert b and b[-1] % p
    leadinv = pow(b[-1],-1,M)
    q = [0]*max(0,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        k = len(a)-len(b)
        q[k] = a[-1]*leadinv % M
        a = sub(a,(0,)*k+scale(b,q[k]))
    return poly(q),a

def rem(a,b):
    return qr(a,b)[1]

def exact(a,b):
    q,r = qr(a,b)
    assert not r
    return q

def solve(a,b,u):
    # Solve a*k=b modulo the monic, degree-one or degree-two u.
    n = len(u)-1
    vec = lambda r: (r+(0,)*n)[:n]
    c = vec(rem(a,u))
    t = vec(rem(b,u))
    if n==1:
        return poly([t[0]*pow(c[0],-1,M)])
    assert n==2
    d = vec(rem((0,)+a,u))
    w = pow(c[0]*d[1]-c[1]*d[0],-1,M)
    return poly([w*(d[1]*t[0]-d[0]*t[1]),w*(c[0]*t[1]-c[1]*t[0])])

F = (1,)
for e in E:
    F = mul(F,poly([-e,1]))
Y0 = L**2 % M
D = ((0,1), (Y0,))
assert F[0] == Y0**2 % M

def reduced(u,v):
    assert not rem(sub(F,mul(v,v)),u)
    while len(u)>3:
        u = exact(sub(F,mul(v,v)),u)
        u = scale(u,pow(u[-1],-1,M))
        v = rem(scale(v,-1),u)
    assert not rem(sub(F,mul(v,v)),u)
    return u,v

def double(P):
    u,v = P
    k = solve(scale(v,2),exact(sub(F,mul(v,v)),u),u)
    return reduced(mul(u,u), add(v,mul(k,u)))

def plus_D(P):
    u,v = P
    v0 = v[0] if v else 0
    if u[0]%p:
        k = (Y0-v0)*pow(u[0],-1,M)
    else:
        g = exact(sub(F,mul(v,v)),u)
        k = (g[0] if g else 0)*pow(Y0+v0,-1,M)
    return reduced(mul(u,(0,1)), add(v,scale(u,k)))

def multiple(n):
    if n==1:
        return D
    a = double(multiple(n//2))
    return plus_D(a) if n%2 else a

u4,v4 = multiple(4)
u62,v62 = multiple(62)
print("independent 4D, 62D:", (u4,v4), (u62,v62))
assert all((x-y)%p==0 for a,b in [(u4,u62),(v4,v62)] for x,y in zip(a,b))
assert (u4[1]**2-4*u4[0])%p != 0
du = poly((b-a)//p for a,b in zip(u4,u62))
h = solve(mul((u4[1],2),v4), scale(du,-1),u4)
def trace(a):
    b = rem(a,u4)+(0,0)
    return (2*b[0]-u4[1]*b[1])%p
I,J = trace(h),trace((0,)+h)
u = -L*I*pow(J,-1,p)%p
print("-(U62-U4)/(19 U' V) mod (19,U), traces, u:",
      [v%p for v in h], I,J,u)
xb = -53
fp = prod(xb+s for s in S if s!=53)
print("good reduction:", len(set(i%p for i in S))==6,
      "branch disk x, f'(x), coefficient of dy:", xb%p,fp%p,
      2*(xb+u)*pow(fp,-1,p)%p)
print("infinity coefficients in t=1/x, y*t^3 = +1,-1:", -1,1)
```
