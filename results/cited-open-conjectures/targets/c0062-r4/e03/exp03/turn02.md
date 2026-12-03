```python
from itertools import permutations
from math import comb
import sympy as sp

t, s = sp.symbols("t s")
u = 1-t**2
pairs = ((0,1),(0,2),(1,2))

def S(r):
    return u**2 + sum(t**j for j in range(1,r))*u**3 + t**r*(1+2*t)*u

def symnum(eta,r):
    # Unnormalized Hall symmetrizer. For the two repeated-part cases at
    # r=2 its stabilizer factor is canceled by the p_1 Pieri coefficient.
    out = 0
    for w in permutations(range(3)):
        a,c = eta[w[0]]-r,r-eta[w[2]]
        inv = tuple(w[i]>w[j] for i,j in pairs)
        for j in range(min(a,c)+1):
            h = (a-j,j,c-j)
            if any(b and n for b,n in zip(inv,h)):
                continue
            out += t**(2*r+sum(inv)-sum(h))*u**sum(n>0 for n in h)
    return out

# The first q derivative of the scalar product is -p_1 d/dp_1
# in one slot. Lower-triangular orthogonalization thus gives the lower
# components of p_1 dP_lambda/dp_1. Removing either corner has derivative
# weight 1-t. The two arm-one cells contribute -2t from the hook product.
for r in range(2,27):
    n0 = symnum((2*r,r,0),r)
    assert sp.expand(n0-S(r)) == 0
    A,B,C = (2*r-1,r+1,0),(2*r-1,r,1),(2*r,r-1,1)
    first = (1-t)*sum(symnum(a,r) for a in (A,B,C))-2*t*n0
    proposed = -(t**2+t**3)*S(r)-t**(r+2)*u**2*(1+t+t**2)
    assert sp.expand(first-proposed) == 0
print("q^0 and q^1 numerator identities agree for r=2..26")

def coeff(p,m,v):
    return sum(int(a)*comb(v-i[0]+m-1,m-1)
               for i,a in p.terms() if v>=i[0])

# Remaining small-r case of the second-strip bound. At fixed s=v-k
# the most adverse k is s+1 because the zeroth series is nondecreasing.
r=2
m=3*r-2
p=sp.Poly(S(r),t)
e=sp.Poly(u**2*(1+t+t**2),t)
def margin(j):
    return (coeff(p,m,2*j+1)-coeff(p,m,j-2)-coeff(p,m,j-3)
            -coeff(e,m,j-r-2))
cut=max(p.degree()+3,e.degree()+r+2)
def tail(poly,v):
    return sum(a*sp.prod(v-i[0]+h for h in range(1,m))/sp.factorial(m-1)
               for i,a in poly.terms())
tailmargin=sp.expand(tail(p,2*s+1)-tail(p,s-2)-tail(p,s-3)-tail(e,s-r-2))
assert all(tailmargin.subs(s,j)==margin(j) for j in range(cut,cut+10))
print("r=2 worst-k margins for s=0..%d:"%(cut-1),[margin(j) for j in range(cut)])
print("r=2 tail for s>=",cut,":",tailmargin,
      "; shifted polynomial:", sp.expand(tailmargin.subs(s,s+cut)))

# Independent comparison with the full-eigenvector data already printed.
expected={(3,3):[0,0,-1],(4,4):[0,0,-1,-12],
          (5,13):[0,0,-1,-15,-117,-634,-2688,-9517,-29319,-80836,
                  -203566,-475421,-1041910]}
for (r,k), data in expected.items():
    p=sp.Poly(-(t**2+t**3)*S(r)-t**(r+2)*u**2*(1+t+t**2),t)
    assert [coeff(p,3*r-2,j) for j in range(k)]==data
print("q-correction agrees with full-eigenvector data, including s>=r")
```
