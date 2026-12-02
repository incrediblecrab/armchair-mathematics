```python
from functools import cache
from itertools import combinations
from math import comb
from sympy import ZZ, Rational, Poly, symbols
from sympy.polys.rings import ring

R, t, u = ring("t,u", ZZ)
one, zero = R.one, R.zero

@cache
def gaussian(a, i):
    if i == 0 or i == a:
        return one
    return gaussian(a-1, i-1) + t**i * gaussian(a-1, i)

h = {}
for a in range(8):
    for b in range(3):
        v = [one] + [zero] * max(0, a+b-1)
        for i in range(a+1):
            for j in range(b+1):
                d = a+b-i-j
                if d < 2:
                    continue
                w = gaussian(a, i) * (1+u if (b,j) == (2,1) else one)
                for k, c in enumerate(h[i,j]):
                    wc = w*c
                    for l in range(1, d):
                        v[k+l] = v[k+l] + wc
        h[a,b] = v

v = h[7,2][:]
A = []
for k in range(5):
    c = v[k]
    A.append(c)
    for j in range(9-2*k):
        v[k+j] = v[k+j] - comb(8-2*k,j)*c
assert not any(v) and A[0] == one

def at(p, t0, u0):
    return sum(int(c)*t0**i*u0**j for (i,j),c in p.items())

def lowest_t(p):
    k = min(i for i,j in p)
    return k, [(j,int(c)) for (i,j),c in sorted(p.items()) if i == k]

print("Q coefficients in descending y order; lowest t power and its (u exponent, coefficient) pairs:")
print([lowest_t(p) for p in A])
print("Q at t=u=0:", [at(p,0,0) for p in A])
y = symbols("y")
def quartic(q,n):
    return Poly.from_list([at(p,Rational(1,q),Rational(1,n-1)) for p in A], y)

Q23 = quartic(2,3)
print("q=2,n=3: 2^21*2 times Q:", (2**22*Q23).all_coeffs())
print("isolators:", Q23.intervals(eps=Rational(1,10)))

s = [4*one]
for k in range(1,7):
    z = k*A[k] if k <= 4 else zero
    for j in range(1,min(k-1,4)+1):
        z = z + A[j]*s[k-j]
    s.append(-z)

@cache
def det(rows,cols):
    if not rows:
        return one
    z = zero
    for k,j in enumerate(cols):
        term = s[rows[0]+j]*det(rows[1:],cols[:k]+cols[k+1:])
        z = z-term if k%2 else z+term
    return z

def shifted(p):
    # (2+v)^D (2+w)^E p(1/(2+v),1/(2+w)), v=q-2, w=n-3.
    D = max(i for i,j in p)
    E = max(j for i,j in p)
    z = {}
    for (i,j),c in p.items():
        for k in range(E-j+1):
            key = D-i,k
            z[key] = z.get(key,0) + int(c)*comb(E-j,k)*2**(E-j-k)
    out = {}
    for (i,k),c in z.items():
        for l in range(i+1):
            key = l,k
            out[key] = out.get(key,0) + c*comb(i,l)*2**(i-l)
    return {k:c for k,c in out.items() if c}

unresolved = []
print("Hermite principal minors: indices, certificate coordinates, support size, minimum nonzero coefficient")
for k in range(1,5):
    for I in combinations(range(4),k):
        p = det(I,I)
        if p and min(p.values()) > 0:
            print(I, "t,u", len(p), int(min(p.values())))
        elif p:
            b = shifted(p)
            print(I, "q-2,n-3", len(b), min(b.values()), "constant", b.get((0,0),0))
            if min(b.values()) < 0 or b.get((0,0),0) <= 0:
                unresolved.append((I,p))
        else:
            print(I, "identically zero")
print("full determinant lowest t term:", lowest_t(det(tuple(range(4)),tuple(range(4)))))
print("unresolved:", [I for I,p in unresolved])
if unresolved:
    for q in [2,3,4,5,7,8,9,11,16,25,32,49,64,127,256,1024,65536]:
        for n in sorted({3,4,5,8,16,32,128,1024,65537,q+1,q*q+1}):
            for I,p in unresolved:
                val = at(p,Rational(1,q),Rational(1,n-1))
                if val < 0:
                    print("WITNESS",q,n,quartic(q,n).as_expr(),I,val)
                    raise SystemExit
```
