```python
from collections import Counter
from functools import cache
from math import gcd

def digits(s):
    return tuple(map(int, s))

def text(a):
    return ''.join(map(str, a))

J, L = digits("01345"), digits("1235")
X, Z = digits("32452132052"), digits("3242352132052")
W = digits("252342152342152342152032")
O = (0,) * 6

# p = lambda - g(lambda), with lambda = omega_2 or rho.
def step(p, i, regular=False):
    n = sum(p)-p[2] if i == 2 else p[2]
    return p[:i] + (int(regular or i == 2) + n - p[i],) + p[i+1:]

def point(a, regular=False):
    p = O
    for i in reversed(a):
        p = step(p, i, regular)
    return p

def ideal(a):
    B = {O}
    for i in reversed(a):
        B |= {step(p,i) for p in B}
    return B

@cache
def reduced(p):
    if p == O:
        return ()
    for i in range(6):
        q = step(p,i)
        if q[i] < p[i]:
            return (i,) + reduced(q)
    raise AssertionError(p)

def below(p, a):
    for i in a:
        q = step(p,i)
        if q[i] < p[i]:
            p = q
    return p == O

x, z, w = map(point, (X,Z,W))
U = w
asc = []
while True:
    i = next((i for i in L if step(U,i)[i] > U[i]), None)
    if i is None:
        break
    U = step(U,i)
    asc.append(i)
UW = tuple(reversed(asc)) + W
AU = ideal(W)
front = list(AU)
while front:
    p = front.pop()
    for i in L:
        q = step(p,i)
        if q not in AU:
            AU.add(q)
            front.append(q)
assert AU == ideal(UW) and len(AU) == 19536
tops = sorted((p for p in AU if below(w,reduced(p))), key=lambda p:(len(reduced(p)),reduced(p)))
assert len(tops) == 84

def form(a,b):
    return (2*sum(u*v for u,v in zip(a,b))
            - a[2]*(sum(b)-b[2]) - b[2]*(sum(a)-a[2]))

@cache
def real(b):
    if min(b) < 0 or form(b,b) != 2:
        return False
    if sum(b) == 1:
        return True
    for i in range(6):
        n = sum(b)-b[2] if i == 2 else b[2]
        v = n-b[i]
        if 0 <= v < b[i]:
            return real(b[:i]+(v,)+b[i+1:])
    return False

def reflected(p,b,regular=False):
    c = (sum(b) if regular else b[2]) - form(p,b)
    return tuple(a+c*v for a,v in zip(p,b))

# Independently count reflections by testing the displacement to EVERY
# coset in I_U, rather than deleting letters of reduced expressions.
# For distinct cosets the displacement determines the unique possible
# primitive positive root. Check both real-root status and exact action.
@cache
def nbr(p):
    result = {}
    for q in AU:
        v = tuple(b-a for a,b in zip(p,q))
        g = gcd(*v)
        if not g or min(v) < 0 < max(v):
            continue
        if min(v) < 0:
            g = -g
        b = tuple(c//g for c in v)
        if real(b) and reflected(p,b) == q:
            result[q] = b
    return result

def degree(p,B):
    assert p in B
    return len(J) + sum(q in B for q in nbr(p))

# rho has trivial stabilizer: equality here tests actual maximal
# representatives, not just whether they are in adjacent cosets.
xr = point(X+J, True)
mx = sorted(((q,b) for q,b in nbr(x).items()
             if len(reduced(q)) > len(X)
             and reflected(xr,b,True) == point(reduced(q)+J,True)),
            key=lambda qb:(len(reduced(qb[0])),qb[1]))
oldroot = digits("011101")
y = reflected(x,oldroot)
assert (y,oldroot) in mx
joint = Counter()
for u in tops:
    B = ideal(reduced(u))
    h = len(reduced(u))+len(J)
    dx,dy,dz = (degree(p,B) for p in (x,y,z))
    if u == w:
        assert (h,dx,dy,dz) == (29,29,30,30)
        continue
    joint[dx > h,dy > h,dz > h] += 1
    if u == U:
        print("U length/degrees x,y,z:",h,dx,dy,dz)
    if dx == h:
        table = [(text(b),len(reduced(q))+5,degree(q,B)) for q,b in mx if q in B]
        print("neutral top:",text(reduced(u)+J),"length:",h,"degrees x,y,z:",(dx,dy,dz))
        print("all maximal upward neighbors (root,length,degree):",table)
print("w<u<=U: (x positive, old detector positive, z positive) -> count:",
      sorted(joint.items()))
```
