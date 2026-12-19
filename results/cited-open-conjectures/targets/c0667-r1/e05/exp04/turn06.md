```python
from fractions import Fraction as F
import sympy as sp

# Hold the seed heads fixed and test every bridge length in the specified
# range. Use common rational gap witnesses for competing sites when possible.
Q = 1 << 64

def spine(d, i):
    s = [0]*(d+6)
    s[2] = s[d+2] = 6
    s[2+i] = 1
    return s

def above(s, a):
    aa, bb, ab2 = a*a, Q*Q, (a*Q)**2
    prev, cur, last, changes = 0, 1, 1, 0
    for v in s:
        prev, cur = cur, (aa-v*bb)*cur-ab2*prev
        if cur:
            sg = 1 if cur>0 else -1
            changes += sg != last
            last = sg
    return changes

def roots(s):
    out = []
    for rank in (1, 2):
        lo, hi = 2*Q, 4*Q
        assert above(s, lo)>=rank and above(s, hi)<rank
        while hi-lo>1:
            a = (lo+hi)//2
            if above(s, a)>=rank:
                lo = a
            else:
                hi = a
        out.append((lo, hi))
    return out

cuts = {}
for i in (1, 3):
    (l1,u1),(l2,u2) = roots(spine(16,i))
    cuts[i] = (u2+Q//20000, l1-Q//20000)
    assert 400*(cuts[i][1]-cuts[i][0])>Q

best = []
nc = 0
for d in range(16,181):
    (l1,u1),(l2,u2) = roots(spine(d,2))
    best.append((l1-u2,u1-l2))
    for i in range(1,(d-1)//2+1):
        if i==2:
            continue
        a,b = cuts[1 if i==1 else 3]
        s = spine(d,i)
        assert above(s,a)==above(s,b)==1, (d,i)
        nc += 1
L,U = min(t[0] for t in best),max(t[1] for t in best)
assert 400*U<Q
print("Seed heads: bridge lengths, other sites certified above 1/400:",len(best),nc)
print("10^12 times g(i=2), uniform floor/ceil:",10**12*L//Q,-(-10**12*U//Q))
print("Dyadic cuts for i=1 and i>=3 (denominator 2^64):",cuts)

# Determine the source of the nonzero plateau for the seed i=m=2.
# q=(x-sqrt(x^2-4))/2, y=q^2. As d -> infinity the two-hub
# off-diagonal tends to zero. These are q times its limiting diagonals.
y = sp.symbols("y")
A = (1-y)**2/((1-y**3)*(1-y**4))
V = 1/(1-y**2)
R = sp.cancel(1-6*y/(1+y)-y*(1-y**3)/(1-y**4))
L = sp.cancel(1-6*y/(1+y)-y*(1-y**2)/(1-y**3)-y**3*V)
assert sp.cancel(R-L-y**3*(V-A)) == 0
print("q times limiting Schur diagonals (left,right):",sp.factor(L),sp.factor(R))
print("Residual (V-A)/y:",sp.factor((V-A)/y))

def limiting_root(f):
    n,d = sp.fraction(f)
    if d.subs(y,0)<0:
        n,d = -n,-d
    f = sp.Poly(n,y)
    assert f.count_roots(F(3,8)**2,F(7,16)**2)==1
    coeff = list(map(int,f.all_coeffs()))
    def sign(q):
        z=q*q
        val=0
        for c in coeff:
            val=val*z+c
        return val
    a,b=F(3,8),F(7,16)
    assert sign(a)>0>sign(b)
    for _ in range(100):
        q=(a+b)/2
        if sign(q)>0:
            a=q
        else:
            b=q
    return b+1/b,a+1/a

l,r = limiting_root(L),limiting_root(R)
lo,hi = l[0]-r[1],l[1]-r[0]
assert lo>0
print("10^18 times limiting gap, floor/ceil:",
      lo*10**18//1,-((-hi*10**18)//1))
```
