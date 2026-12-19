```python
from fractions import Fraction as F
from itertools import permutations
from collections import Counter
import sympy as s

target = F(89, 325)

# In B, a 13-element in the simple ^2E6(2) factor of the 2A
# centralizer is regular semisimple. Verify this on all 72 E6 roots.
A = 2*s.eye(6)
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
I = s.eye(6)
W = I
reflections = []
for i in range(6):
    r = I.copy()
    r[i,:] -= A[i,:]
    W = W*r
    reflections.append(r)
op = 2*W + I
assert abs(op.det()) == 39
v = next(op.adjugate()[:,i].applyfunc(lambda n:n%13) for i in range(6)
         if any(n%13 for n in op.adjugate()[:,i]))
assert all(n%13 == 0 for n in op*v)
roots = {tuple(I[:,i]) for i in range(6)}
todo = list(roots)
while todo:
    u = s.Matrix(todo.pop())
    for r in reflections:
        z = tuple(r*u)
        if z not in roots:
            roots.add(z)
            todo.append(z)
killed = sum(int((s.Matrix(z).T*A*v)[0])%13 == 0 for z in roots)
assert len(roots) == 72 and killed == 0
assert s.n_order(-2%13,13) == 12
print("E6 Coxeter torus: order",abs(op.det()),"13-vector",list(v),
      "vanishing roots",killed,"of",len(roots))
# Its centralizer therefore has order 39/3=13 in the simple group.
# In H=2.^2E6(2).2 its centralizer has order at most 52.

def mul(a,b):
    return tuple(a[i] for i in b)

def invol_type(p):
    return sum(i!=v for i,v in enumerate(p))//2

# ATLAS local data: C_B(11A)=11 x S5 and C_B(13A)=13 x S4.
# For 11, H contains order 33, so its involution must have a
# multiple-of-3 centralizer in S5. For 13, use the order bound above.
# B has a single class of each prime order. In each complement there
# are just two involution classes; the tests select one, not a union.
b = F(2,23) + F(2,31) + F(2,47)
# 23,31,47 are absent from H and occur to exponent one in |B|.
# At least two classes of each: for 23 this follows already from
# the split rational 23-classes of M and the odd lift from B to 2.B.
print("B 2A disjoint absent-prime subtotal",b)
for p,n in [(11,5),(13,4)]:
    J = list(permutations(range(n)))
    e = tuple(range(n))
    iv = [t for t in J if t!=e and mul(t,t)==e]
    def allowed(t):
        c = sum(mul(y,t)==mul(t,y) for y in J)
        return c%3==0 if p==11 else p*c<=52
    types = {invol_type(t) for t in iv if allowed(t)}
    assert types == {1}
    T = [t for t in iv if invol_type(t) in types]
    cnt = Counter()
    for y in J:
        if all(mul(y,t)!=mul(t,y) for t in T):
            z, o = y, 1
            while z!=e:
                z, o = mul(z,y), o+1
            cnt[p*o] += 1
    pieces = {m:F(a,p*len(J)) for m,a in sorted(cnt.items())}
    print("B 2A",p,"involution type=transposition; missed pieces",pieces)
    b += sum(pieces.values())
print("B 2A certified all-orders subtotal",b,"margin",b-target)

# C_M(13B) = 13^(1+2):SL2(3). Realize the order-24 complement
# on the extraspecial group's quotient by its centre, over F13.
def mm(a,b):
    x,y,z,w=a
    X,Y,Z,W=b
    return ((x*X+y*Z)%13,(x*Y+y*W)%13,(z*X+w*Z)%13,(z*Y+w*W)%13)
e=(1,0,0,1)
i=(5,0,0,8)
j=(0,1,12,0)
h=tuple(((-a+b+c+d)*7)%13 for a,b,c,d in zip(e,i,j,mm(i,j)))
Q={e}
todo=[e]
while todo:
    a=todo.pop()
    for r in [i,j,h]:
        z=mm(a,r)
        if z not in Q:
            Q.add(z)
            todo.append(z)
def order(a):
    x,n=a,1
    while x!=e:
        x,n=mm(x,a),n+1
    return n
dist=Counter(map(order,Q))
assert dist == {1:1,2:1,3:8,4:6,6:8}
for x,y,z,w in Q:
    if order((x,y,z,w))==3:
        assert ((x-1)*(w-1)-y*z)%13!=0
print("13B complement order distribution",dict(sorted(dist.items())))

# A 13B in 2.B would have no commuting element of order 4 in B:
# modulo the central involution its 2-Sylow Q8 becomes at most V4.
# But B has 52A and just one 13-class, so no 13B lies in 2.B.
# The unique 13B-part of an order-39 element now counts its class
# mass without any fusion ambiguity. Each of the 8 order-3 matrices
# fixes only the centre (size 13) of 13^(1+2), hence has 13^2
# conjugate order-3 lifts. This slice is disjoint from the 13A slice.
part13b = F(8*13**2, 24*13**3)
# Retain Turn 4's prime-centralizer slices and its regular unipotent
# in C_M(13A), but do NOT need its separate assertion about 105A.
common = (F(1,29)+F(1,41)+F(2,59)+F(2,71)+F(1,51)+F(2,119)
          +F(1,57)+F(2,95)+F(2,69)+F(2,93)+F(1,117))
# C_M(47) has order 94: its 47'-factor has exponent 2 by max
# order 119, and rank >1 would give order 94 in B (max order 70).
# Co1 has no 47, so both odd classes 47A,B miss the 2B stabilizer.
for t,extra in [("2A",part13b),("2B",F(2,94))]:
    v=common+extra
    print("M",t,"odd subtotal",v,"margin",v-target,"excludes",v>=target)
b2b = F(1,13)+F(1,17)+F(1,19)+F(2,31)+F(2,47)
print("B 2B absent-prime all-orders subtotal",b2b,"margin",b2b-target)
```
