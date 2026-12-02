```python
# Resolve the only zero target on the feasible set: a=b=4, d=6.
from itertools import permutations
from math import comb, prod
import sympy as s

u = s.symbols("u")
Q = s.Rational
def P(x):
    return s.Poly(x, u, domain=s.QQ)

Z, I, V = P(0), P(1), P(1+u)
F = P(u**2 - 38*u + 9)
L, R = Q(23833,100000), Q(23834,100000)
alpha = 19 - 4*s.sqrt(22)
assert L < alpha < R and s.simplify(F.eval(alpha)) == 0

def parts(d, n=4, cap=6):
    if n == 0:
        if d == 0:
            yield ()
        return
    for i in range(min(d,cap),-1,-1):
        for t in parts(d-i,n-1,i):
            yield (i,)+t

def mon(l):
    orb = set(permutations(l))
    return sum((4**(a+b) * V**min(i,j) *
                P(sum(comb(abs(i-j),2*k)*(-u)**k for k in range(abs(i-j)//2+1)))
                for a,b,i,j in orb), Z).mul_ground(Q(1,len(orb)))

e = [I, P(10), 32*I+V, 32*I+8*V, 16*V]
h = [I]
for k in range(1,10):
    h.append(sum(((-1)**(j-1)*e[j]*h[k-j] for j in range(1,min(4,k)+1)), Z))

def schur(l):
    det = Z
    for p in permutations(range(4)):
        ix = [l[i]-i+p[i] for i in range(4)]
        if min(ix) >= 0:
            inversions = sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
            det += (-1)**inversions * prod((h[k] for k in ix), start=I)
    dim = prod(Q(l[i]-l[j]+j-i,j-i) for i in range(4) for j in range(i+1,4))
    return det.mul_ground(1/dim)

source, target = {}, {}
for d in range(7):
    ps = list(parts(d))
    M = {l:mon(l) for l in ps}
    source.update({("M",l):p for l,p in M.items()})
    below = {l:{m for m in ps if m!=l and all(sum(l[:i])>=sum(m[:i]) for i in (1,2,3))}
             for l in ps}
    S = {l:schur(l) for l in ps} if d==6 else {}
    for l in ps:
        for m in below[l]:
            if any(m in below[r] for r in below[l]):
                continue
            source["Mdiff",l,m] = M[l]-M[m]
            if d==6:
                target["Sdiff",l,m] = S[l]-S[m]

for name, polys in [("source",source),("target",target)]:
    contact = []
    for label,p in polys.items():
        if p.rem(F).is_zero:
            contact.append(label)
            print(label, "=", s.factor(p.as_expr()), "signs at L,R:",
                  s.sign(p.eval(L)), s.sign(p.eval(R)))
        else:
            assert p.eval(L)>0 and p.count_roots(L,R)==0, (label,p)
    print(name, "strictly positive on entire isolating interval:",len(polys)-len(contact),
          "zero at alpha:",len(contact))
```
