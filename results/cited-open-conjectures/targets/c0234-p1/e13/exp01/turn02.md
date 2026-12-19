```python
from fractions import Fraction
from math import comb, gcd, prod
import sympy as sp
from sympy.polys.fields import field

# Rebuild inputs for the same signed doubling map, so its all-field
# conclusion at m=11 need not rely on an unlisted table of odd halves.
def seed11(b):
    h, one = b+1, b**0
    if not b or not h or not b+2:
        return None
    # In z=Y-1 solve 1+b(1+z)^6 c-h(1+z)c^2 = 0 modulo z^5.
    c = [one]
    for j in range(1,5):
        e = b*sum(comb(6,j-i)*c[i] for i in range(j))
        e -= h*sum(c[i]*c[l] for i in range(j) for l in range(j)
                   if i+l in (j,j-1))
        c.append(e/(b+2))
    A = [one*((-1)**j*comb(5,j)) for j in range(6)]
    P = [-h*sum(c[i]*comb(i,j)*(-1)**(i-j) for i in range(j,5))
         for j in range(5)] + [b]
    rev = []
    for j in range(11,0,-1):
        if not A or not P or not A[-1] or not P[-1]:
            return None
        if j%2:
            a = P[-1]/A[-1]
            P = [s-a*t for s,t in zip(P,A)]
            assert not P.pop()
        else:
            a = A[-1]/P[-1]
            A = [A[0]] + [s-a*t for s,t in zip(A[1:],P)]
            assert not A.pop()
        rev.append(a)
    assert A == [one] and not P
    return rev[::-1]

def half_matrix(w):
    N = len(w)+1
    zero, one = w[0]*0, w[0]**0
    A,B,C,D = [[zero]*N for _ in range(4)]
    A[0] = D[0] = one
    for j,a in enumerate(w):
        pairs = ((B,A),(D,C)) if j%2 == 0 else ((A,B),(C,D))
        for dest,src in pairs:
            for i in range(j+1):
                if src[i]:
                    dest[i+1] += a*src[i]
    return A,B,C,D

def transport(w,h):
    m = len(w)
    assert m%2 and h and all(w)
    A,B,C,D = half_matrix(w)
    b = B[m]
    assert b and all(not (B[j]+h*C[j]) for j in range(m))
    v = []
    for j,a in enumerate(w):
        s = (-1)**j * a**0
        v.extend((s, s*a*(h if j%2 else a**0)))
    A,B,C,D = half_matrix(v)
    lead = h**(m//2)*b
    assert lead and A[-1]-D[-1] == lead
    assert all(not (A[j]-D[j]) for j in range(2*m))
    return v, lead

def replay(word,k):
    zero = 0*word[0]
    L,R = [zero]*(k+1),[zero]*(k+1)
    left,right = [tuple(L)],[tuple(R)]
    for j,a in enumerate(word):
        assert a
        target,fixed,hist = (L,R,left) if j%2==0 else (R,L,right)
        target[0] += a
        for i in range(2,k+1):
            t = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            target[i] = t-fixed[i]
            if j%2==0 and i==2:
                target[1] = target[2]
        hist.append(tuple(target))
    assert not any(L+R)
    counts = len(set(left[:-1])),len(set(right[:-1]))
    assert counts == (len(word)//2,)*2
    return counts

G = 0
for t in (-3,1,2,3):
    b = Fraction(t)
    w = seed11(b)
    if w is None:
        print("rational input unusable:",t)
        continue
    v,lead = transport(w,b+1)
    N = prod(abs(a.numerator)*a.denominator for a in [b,b+1]+w)
    G = gcd(G,N)
    print("rational b =",t,"trace coefficient =",lead,
          "Eq(1) at k=40:",replay(v+[-a for a in v],40))
print("common bad reduction primes and valuations:",sp.factorint(G))

F,T = field("T",sp.GF(2))
w = [T,T,T,T+1]+[F.one]*7
v,lead = transport(w,F.one)
print("F2(T): trace coefficient =",lead,"; Eq(1) at k=40:",replay(v+v,40))

F,T = field("T",sp.GF(3))
w = seed11(T)
if w is None:
    print("F3(T): repeated-root input unusable")
else:
    v,lead = transport(w,T+1)
    bad = sorted({str(f) for a in w+[T,T+1] for poly in (a.numer,a.denom)
                  for f,e in poly.factor_list()[1]})
    print("F3(T): trace coefficient =",lead,"; complete excluded factors:",bad)
```
