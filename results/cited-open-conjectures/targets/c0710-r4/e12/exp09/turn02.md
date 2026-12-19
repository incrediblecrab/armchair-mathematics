```python
from math import prod, gcd, isqrt

# Test whether the three known rational classes actually rule out a
# 17-adic annihilator; Mordell-Weil rank >= 3 alone does not do that.
p, M = 17, 289
S = (0, 1, 2, 5, 7, 15, 26, 40)
L = prod(S[1:])
E = tuple(-L//i for i in S[1:])
assert len(set(e % p for e in E)) == 7

def poly(a):
    a = [v % M for v in a]
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def add(a,b):
    return poly((a[i] if i < len(a) else 0)+(b[i] if i < len(b) else 0)
                for i in range(max(len(a),len(b))))

def scale(a,c):
    return poly(c*t for t in a)

def sub(a,b):
    return add(a,scale(b,-1))

def mul(a,b):
    if not a or not b:
        return ()
    r = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            r[i+j] += x*y
    return poly(r)

class BadChart(Exception):
    pass

def inv(t):
    if not t % p:
        raise BadChart
    return pow(t,-1,M)

def divrem(a,b):
    c = inv(b[-1])
    q = [0]*max(0,len(a)-len(b)+1)
    a = list(a)
    while len(a) >= len(b):
        k = len(a)-len(b)
        s = a[-1]*c % M
        q[k] = s
        for j,v in enumerate(b):
            a[k+j] = (a[k+j]-s*v) % M
        while a and not a[-1]:
            a.pop()
    return poly(q),tuple(a)

def rem(a,b):
    return divrem(a,b)[1]

def exact(a,b):
    q,r = divrem(a,b)
    assert not r
    return q

def pinv(a,u):
    r,s = u,rem(a,u)
    h,k = (), (1,)
    while s:
        if not s[-1] % p:
            raise BadChart
        q,t = divrem(r,s)
        r,s = s,t
        h,k = k,sub(h,mul(q,k))
    if len(r) != 1:
        raise BadChart
    return rem(scale(h,inv(r[0])),u)

F = (1,)
for e in E:
    F = mul(F,poly([-e,1]))

def jac(A,B):
    u,v = A
    h,w = B
    if A == B:
        c = rem(mul(exact(sub(F,mul(v,v)),u),pinv(scale(v,2),u)),u)
    else:
        c = rem(mul(sub(w,v),pinv(u,h)),h)
    v = add(v,mul(u,c))
    u = mul(u,h)
    while len(u)>4:
        h = exact(sub(F,mul(v,v)),u)
        u = scale(h,inv(h[-1]))
        v = rem(scale(v,-1),u)
    assert not rem(sub(F,mul(v,v)),u)
    return u,v

def trace(h,u):
    ans = 0
    for j in range(len(u)-1):
        r = rem((0,)*j+h,u)
        ans += r[j] if j<len(r) else 0
    return ans % p

def signature(A,B):
    u,v = A
    h,w = B
    der = poly(i*u[i] for i in range(1,len(u)))
    du = poly(((b-a) % M)//p for a,b in zip(u,h))
    # For corresponding simple roots, (X_B-X_A)/17 = -du/u'.
    z = rem(mul(scale(du,-1),pinv(mul(der,v),u)),u)
    return tuple(trace((0,)*j+z,u) for j in range(3))

def log_row(x,y):
    P = (poly([-x,1]),poly([y]))
    assert not rem(sub(F,mul(P[1],P[1])),P[0])
    multiples = {1:P}
    seen = {}
    for n in range(2,1201):
        half = n//2
        splits = dict.fromkeys([half] + list(range(1,min(half,24)+1))
                                + list(range(half,max(0,half-8),-1)))
        for k in splits:
            if k not in multiples or n-k not in multiples:
                continue
            try:
                C = jac(multiples[k],multiples[n-k])
            except BadChart:
                continue
            multiples[n] = C
            break
        else:
            continue
        if len(C[0]) != 4:
            continue
        key = tuple(tuple(a % p for a in f)+(0,)*(size-len(f))
                    for f,size in zip(C,(4,3)))
        if key in seen:
            m = seen[key]
            try:
                row = signature(multiples[m],C)
            except BadChart:
                continue
            print("m,n; Mumford(mP), Mumford(nP); log((n-m)P)/17 mod 17:",
                  m,n,multiples[m],C,row)
            return row
        seen[key] = n
    raise RuntimeError("no usable collision found")

print("odd model F ascending mod 289:",F)
P = [(0,pow(L,3,M))]
for a,b,h in [(-21,1,31920),(-3,2,4851)]:
    assert h*h == prod(a+i*b for i in S)
    P.append((L*b*pow(a,-1,M) % M, L**3*h*pow(a,-4,M) % M))
print("three odd-model points mod 289:",P)
rows = [log_row(x,y) for x,y in P]
a,b,c = rows
det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
          for i in range(3)) % p
print("log determinant mod 17:",det)

# In [0,N-1] a positive affine embedding t+d*S has d=1 since 2*40>N-1.
# At ratio 1/24 it forces a square multiple of (a,q)=(1-24*t,24).
# Negative orientation with negative step gives the same scores by reversal.
for N in (55,56,57):
    scores = []
    for t in range(N-max(S)):
        vals = [1+24*(j-t) for j in range(N)]
        scores.append(sum(v>=0 and isqrt(v)**2==v for v in vals))
    print("N, forced scores in increasing placement t:",N,scores)
```
