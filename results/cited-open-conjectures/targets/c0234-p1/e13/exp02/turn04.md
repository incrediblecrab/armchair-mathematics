```python
import numpy as np
from sympy import Poly, symbols

p = 23
y = symbols("y")
def f(e):
    return Poly(e, y, modulus=p)

Y, one, zero = f(y), f(1), f(0)
M, K = (Y-1)**8, (Y-3)**3
I = M.invert(K)
A = (one-Y)**8 * (one-pow(3,-1,p)*Y)**3

def crt(r, s):
    return r + M*((s-r)*I).rem(K)

def coeff(a):
    return np.array([int(a.nth(j)) % p for j in range(12)], dtype=np.int32)

def replay(word, k):
    L, R = [0]*(k+1), [0]*(k+1)
    seen = [set(), set()]
    for j,x in enumerate(word):
        assert x % p
        side = j % 2
        m, fixed = (R,L) if side else (L,R)
        seen[side].add(tuple(m))
        m[0] = (m[0]+x) % p
        for i in range(2,k+1):
            rhs = R[0]*L[i-2] if i%4 >= 2 else L[0]*R[i-2]
            m[i] = (rhs-fixed[i]) % p
            if i == 2 and not side:
                L[1] = L[2]
        assert all((L[i]+R[i]-(R[0]*L[i-2] if i%4>=2 else L[0]*R[i-2])) % p == 0
                   for i in range(2,k+1))
    assert not any(L+R)
    return tuple(map(len,seen))

# Complete the singular part of the census for the SAME two-node A.
singular = [(h,v) for h in range(2,p) for v in range(1,p)
            if (1+3*v*((h-1)*3**11-h*v)) % p == 0
            and ((h+1) % p == 0 or ((h-1)*3**11-2*h*v) % p == 0)]
print("singular (h,c(3)):", singular, flush=True)
assert singular and all(h == 22 for h,v in singular)

# Y(2hc-bY^11)^2 = b^2 Y^23 + 4h mod M. Its RHS vanishes mod M
# in this characteristic, so 2hc-bY^11 must be divisible by (Y-1)^4.
basis = [crt((Y-1)**j,zero) for j in range(4,8)]
basis_array = np.stack([coeff(a) for a in basis])
ac = coeff(A)
inv = np.array([0]+[pow(i,-1,p) for i in range(1,p)], dtype=np.int32)
places = np.array([p**j for j in range(4)], dtype=np.int32)

for h,v in singular:
    b = h-1
    assert (b*b*Y**23+4*h).rem(M).is_zero
    r = (b*pow(2*h,-1,p)*Y**11).rem(M)
    T, s = Y+3, f(v)
    slope = 3*(b*3**11-2*h*v) % p
    for j in (1,2):
        residual = one+T*s*(b*T**11-h*s)
        s -= int(residual.nth(j))*pow(slope,-1,p)*Y**j
    c0 = crt(r,s.compose(Y-3))
    assert (one+Y*c0*(b*Y**11-h*c0)).rem(A).is_zero
    base = coeff(c0)
    count, first = 0, None
    for start in range(0,p**4,4096):
        ids = np.arange(start,min(start+4096,p**4),dtype=np.int32)
        digits = (ids[:,None]//places) % p
        P = (-h*(base+digits@basis_array)) % p
        P[:,11] = b
        a = np.broadcast_to(ac,P.shape).copy()
        for j in range(23,0,-1):
            i, t = j//2, (j-1)//2
            keep = (a[:,i]!=0) & (P[:,t]!=0)
            if not np.all(keep):
                ids, a, P = ids[keep], a[keep], P[keep]
            if j%2:
                x = (P[:,t]*inv[a[:,i]]) % p
                P = (P-x[:,None]*a) % p
            else:
                x = (a[:,i]*inv[P[:,t]]) % p
                a[:,1:] = (a[:,1:]-x[:,None]*P[:,:-1]) % p
        assert np.all(a[:,0]==1) and not np.any(a[:,1:]) and not np.any(P)
        count += len(ids)
        if first is None and len(ids):
            first = int(ids[0])
    print("h,v,total jets,legal peels:",h,v,p**4,count,flush=True)
    if first is not None:
        digits = tuple((first//p**j)%p for j in range(4))
        c = c0 + sum((d*e for d,e in zip(digits,basis)),zero)
        a,P,rev = A,b*Y**11-h*c,[]
        assert (one+Y*c*P).rem(A).is_zero
        for j in range(23,0,-1):
            assert (a.degree(),P.degree()) == (j//2,(j-1)//2)
            num,den = (P.LC(),a.LC()) if j%2 else (a.LC(),P.LC())
            x = int(num)*pow(int(den),-1,p) % p
            rev.append(x)
            if j%2:
                P -= x*a
            else:
                a -= x*Y*P
        assert (a,P)==(one,zero)
        w = tuple(reversed(rev))
        full = w+tuple(-x % p for x in w)
        print("first jet digits,half:",digits,w)
        for k in (41,42):
            counts = replay(full,k)
            assert counts == (23,23)
            print("k,distinct L/R,final edge:",k,counts,"zero",flush=True)
```
