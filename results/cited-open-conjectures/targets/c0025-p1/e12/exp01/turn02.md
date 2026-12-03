```python
from collections import deque
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm, prod
import numpy as np
import sympy as s
from sympy.matrices.normalforms import smith_normal_form

I = np.eye(4, dtype=int)
A = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]])
D = np.fliplr(I) @ np.diag([2,2,1,1])
gens = []
for i in range(4):
    a = I.copy()
    a[i] -= A[i]
    gens.append(a)
key = lambda a: tuple(map(int,a.flat))
W = {key(I): (I,"")}
todo = deque(W.values())
while todo:
    a, word = todo.popleft()
    for i,b in enumerate(gens,1):
        z = a @ b
        if key(z) not in W:
            W[key(z)] = (z,word+str(i))
            todo.append(W[key(z)])
assert len(W) == 1152

x = s.symbols("x")
q, r = 2*x*x, 2*x
a6 = q*q-q+1
bm, bp = [q*q+(q+1)*(1+sign*r) for sign in (-1,1)]
forms = [(q-1)**2,q*q-1,(q-1)*(q-r+1),(q-1)*(q+r+1),q*q+1,
         (q+1)**2,(q-r+1)**2,(q+r+1)**2,a6,bm,bp]
at8 = lambda p: int(p.subs(x,2))
found = {}
seen = set()
for w,word in W.values():
    B = w @ D
    if key(B) in seen:
        continue
    orbit = {key(B)}
    todo = [B]
    while todo:
        b = todo.pop()
        for g in gens:
            z = g @ b @ g
            if key(z) not in orbit:
                orbit.add(key(z))
                todo.append(z)
    seen.update(orbit)
    M = x*s.Matrix(B)-s.eye(4)
    d = s.Poly(M.det(),x).as_expr()
    if at8(d)<0:
        d=-d
    j, = [j for j,p in enumerate(forms) if s.expand(d-p)==0]
    found[j] = (word or "id",1152//len(orbit),M)
assert len(seen)==1152 and len(found)==11
assert sum(F(1,c) for _,c,_ in found.values())==1

# To certify generic cyclicity, exhibit a 3-minor which is a unit
# after inverting 2 and x, or a Bezout combination of the 3-minors.
idx = list(combinations(range(4),3))
for j in (1,8,9,10):
    word,c,M=found[j]
    minors=[(i,k,s.Poly(M.extract(i,k).det(),x,domain=s.QQ))
            for i in idx for k in idx]
    simple=[(i,k,p.as_expr()) for i,k,p in minors if len(p.terms())==1
            and abs(int(p.LC()))>0 and abs(int(p.LC())).bit_count()==1]
    print("order8, word, centralizer:",at8(forms[j]),word,c)
    if simple:
        print("  0-based minor:",min(simple,key=lambda t:s.count_ops(t[2])))
    else:
        h=s.Poly(0,x,domain=s.QQ)
        coeff={}
        for i,k,p in minors:
            if not p:
                continue
            if not h:
                h=p
                coeff[(i,k)]=s.Poly(1,x,domain=s.QQ)
            else:
                u,v,h=s.gcdex(h,p)
                coeff={t:u*z for t,z in coeff.items() if u*z}
                if v: coeff[(i,k)]=v
            if h.degree()==0:
                break
        den=lcm(*(int(z.q) for p in coeff.values() for z in p.all_coeffs()))
        witness={k:(p*den).as_expr() for k,p in coeff.items()}
        assert s.expand(sum(witness.get((i,k),0)*p.as_expr() for i,k,p in minors)-den*h.as_expr())==0
        print("  combined minor:",den*h.as_expr(),"coefficients:",witness)

# A shift with nonnegative coefficients certifies positivity for x>=2.
for p in (a6,bm,bp):
    growth=s.Poly(s.expand((p.subs(x,x+1)-p).subs(x,x+2)),x)
    assert all(v>=0 for v in growth.all_coeffs()) and growth.TC()>0
    print("growth certificate",at8(p),growth.as_expr())
assert s.expand(bm*bp-(q**4-q*q+1))==0
assert s.expand(sum(forms)-(11*q*q+9*q+5))==0
for p in (q*q-1,a6,bm,bp):
    assert all(v>=0 for v in s.Poly((p-q*q/2).subs(x,x+2),x).all_coeffs())

S = (1-F(3,57))/6+(1-F(1,37))/12+(1-F(1,109))/12
suz = (1-F(1,57))/6+(1-F(1,37))/12+(1-F(1,109))/12
# If exp_odd(H) is coprime to q^2+1 and to one of B_+, B_-:
U = ((1-F(1,5))+(1-F(1,13)))/8+(1-F(1,65))/16+(1-F(1,37))/12
# Subfield q=b^p, q>=32: b<=q/16, sum of its 11 torus
# orders <=17*b^2, each of the four ambient cyclic orders >=q^2/2.
sub = F(7,12)*(1-F(34,256))
print("uniform bounds: Sp4 envelope, Suzuki 3-row, SU3/Phi12-normalizer, subfield(q>=32)")
print(S,suz,U,sub)
assert S==F(24639,76627) and min(suz,U,sub)>S>F(89,325)
print("minimum certificate gap",S-F(89,325))
def odd_exp_at(v):
    ds=[]
    for _,_,M in found.values():
        sn=smith_normal_form(M.subs(x,v),domain=s.ZZ)
        ds.append(max(abs(int(z)) for z in sn.diagonal()))
    return lcm(*ds)
e2=odd_exp_at(1)
print("q=8 subfield odd exponent:",e2,"divides 8^4-1:",(8**4-1)%e2==0)
```
