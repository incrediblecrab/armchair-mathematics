```python
from math import gcd

p, M = 11, 11**4
R = (0, 361, 576, 676, 729)
S = (0, 1, 3, 8, 46, 51, 53, 54)

def poly(v):
    v = [z % M for z in v]
    while v and not v[-1]:
        v.pop()
    return tuple(v)

def at(a, i):
    return a[i] if i < len(a) else 0

def add(a, b, sign=1):
    return poly(at(a,i) + sign*at(b,i) for i in range(max(len(a),len(b))))

def scale(a, k):
    return poly(k*z for z in a)

def mul(a, b):
    c = [0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return poly(c)

def divrem(a, u):
    assert u[-1] == 1
    q = [0]*max(0,len(a)-len(u)+1)
    while len(a) >= len(u):
        j = len(a)-len(u)
        q[j] = a[-1]
        a = add(a, (0,)*j + scale(u,a[-1]), -1)
    return poly(q), a

def rem(a,u):
    return divrem(a,u)[1]

def exact(a,u):
    q,r = divrem(a,u)
    assert not r
    return q

def inv(a,u):
    a = rem(a,u)
    h,k = at(a,0),at(a,1)
    if len(u)==2:
        return (pow(h,-1,M),)
    assert len(u)==3
    d = h*(h-u[1]*k)+u[0]*k*k
    return scale((h-u[1]*k,-k),pow(d,-1,M))

F = (1,)
for r in R:
    F = mul(F,poly((-r,1)))

def compose(A,B,doubling):
    u,v = A
    h,z = B
    if doubling:
        rhs = exact(add(F,mul(v,v),-1),u)
        corr = rem(mul(rhs,inv(scale(v,2),u)),u)
    else:
        corr = rem(mul(add(z,v,-1),inv(u,h)),h)
    v = add(v,mul(u,corr))
    u = mul(u,h)
    while len(u)>3:
        t = exact(add(F,mul(v,v),-1),u)
        u = scale(t,pow(t[-1],-1,M))
        v = rem(scale(v,-1),u)
    v = rem(v,u)
    assert not rem(add(F,mul(v,v),-1),u)
    return u,v

QR = {x*x % p for x in range(p)}
print("finite translates for each character:",
      [[t for t in range(p) if all((t+i)%p in ({0}|{s*a%p for a in QR}) for i in S)]
       for s in (1,2)])
assert 3229200**2 == __import__('math').prod(936-r for r in R)
D = (poly((-936,1)),poly((3229200,)))
known = {1:D}
seen = {}
done = False
for k in range(2,801):
    for j in range(k//2,0,-1):
        if j not in known or k-j not in known:
            continue
        try:
            A = compose(known[j],known[k-j],j==k-j)
        except ValueError:  # This addition chart requires a nonunit inverse.
            continue
        known[k] = A
        break
    else:
        continue
    u,v = A
    if len(u)!=3:
        continue
    derivative = (u[1],2)
    try:
        g = inv(mul(derivative,v),u)
    except ValueError:
        continue
    key = tuple(z%p for z in (*u[:2],at(v,0),at(v,1)))
    if key not in seen:
        seen[key] = k
        continue
    j = seen[key]
    u0,v0 = known[j]
    diff = [u[i]-u0[i] for i in (0,1)]
    pe = gcd(M,gcd(*diff))
    if pe==M:
        continue
    assert pe%p==0
    # Matched roots move by -delta_u/u'. Divide also by W=v.
    h = rem(mul(scale(poly(z//pe for z in diff),-1),g),u)
    def trace(h):
        return (2*at(h,0)-u[1]*at(h,1))%p
    I,J = trace(h),trace(rem(mul((0,1),h),u))
    assert I or J
    print("M =",M,"multiples j,k =",j,k,"difference =",k-j)
    print("jD, kD (Mumford u,v; ascending, W=v):",known[j],A)
    print("root displacement order factor =",pe,
          "displacement/(factor*W) mod (11,u) =",tuple(i%p for i in h))
    print("log((k-j)D)/factor mod 11 for dU/W, U*dU/W:",I,J)
    print("primitive annihilator (b,c) mod 11, normalized:",
          ((-J*pow(I,-1,p))%p,1) if I else (1,0))
    done = True
    break
assert done

benchmark = {i for i in range(57) if __import__('math').isqrt(1+24*i)**2==1+24*i}
print("benchmark overlap at the three possible placements:",
      [len(benchmark & {s+t for s in S}) for t in range(3)])
```
