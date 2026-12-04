```python
import sympy as S
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog

# Six rows of width P+Q+B, successive gaps P,Q,P,Q,P.
# E is the excess over the forced 4B letters >=3. At scale one E=0 or 1.
P,Q,B,E,D,R,u,v,t,h2,h3,h4,h5,F,G = X = S.symbols(
    "P Q B E D R u v t h2 h3 h4 h5 F G")
W = P+Q+B
z = E-u-v-t
h6 = D-h2-h3-h4-h5
H = R-F-G
rows = [(W,0,0,0),
        (P-h2,Q+B+h2,0,0),
        (Q-h3,P-u+h3,B+u,0),
        (P-h4,Q-v+h4,B+v-F,F),
        (Q-h5,P-t+h5,B+t-G,G),
        (P-h6,Q-z+h6,B+z-H,H)]
mu = (W+3*P+2*Q-D,2*P+3*Q+B+D-E,4*B+E-R,R)
assert all(S.expand(sum(row)-W)==0 for row in rows)
assert all(S.expand(sum(row[j] for row in rows)-mu[j])==0 for j in range(4))

# D is the deficit from the maximal number of 1s. Partition order at
# scale one gives 2D<=2P+E and 2R<=4B+E, hence D<=P and R<=2B.
params = [P-B,Q-B,B-E,E,D,P-D,R,2*B-R]
raw = params+[x for row in rows for x in row]
for i,gap in enumerate((P,Q,P,Q,P),1):
    for j in range(1,5):
        raw.append(gap+sum(rows[i-1][:j-1])-sum(rows[i][:j]))
for i in range(6):
    for j in range(1,4):
        raw.append(sum(row[j-1] for row in rows[:i])-sum(row[j] for row in rows[:i+1]))
deficits = [u,v,t,z,h2,h3,h4,h5,h6,u-h2,v-h3,t-h4,z-h5]
four = [F,G,H,P-B-u+F,Q-B-v+G,P-B-t+H,
        Q-F,P-G,B+u-F,B+v-F,B+t-G,B+z-H,
        2*B+u+v-2*F-G,3*B+u+v+t-R-F-G]
reduced = params+deficits+four

def normals(es):
    out = set()
    for e in es:
        e = S.expand(e)
        coeff = tuple(int(e.coeff(x)) for x in X)
        assert S.expand(e-sum(a*x for a,x in zip(coeff,X)))==0
        if any(coeff):
            out.add(coeff)
    return out

def implies(src,dst):
    rows = sorted(normals(src))
    mat = np.array(rows,dtype=float).T
    goals = normals(dst)-set(rows)
    for goal in goals:
        lp = linprog(np.ones(len(rows)),A_eq=mat,b_eq=goal,bounds=(0,None),method="highs")
        assert lp.success, goal
        q = [Fraction(float(x)).limit_denominator(10000) for x in lp.x]
        assert min(q)>=0 and all(sum(k*r[j] for k,r in zip(q,rows))==a
                                  for j,a in enumerate(goal)), goal
    return len(goals)
print("exact nontrivial implications, raw -> reduced and reverse:",
      implies(raw,reduced),implies(reduced,raw),flush=True)

i,j,k,l,m = syms = S.symbols("i j k l m")
def coeffpos(e):
    return all(c>=0 for c in S.Poly(S.expand(e),*syms).coeffs())
def ok(sub):
    return all(coeffpos(S.sympify(e).xreplace(sub)) for e in four)

# Zero excess: u=v=t=z=0, h2=...=h5=0. The independent polygon is
# F,G,H>=0, each <=B, F+G+H=R, 2F+G<=2B, R+F+G<=3B.
base = {E:0,u:0,v:0,t:0}
def zero(b,r,f,g):
    return ok(dict(base)|{P:b+l,Q:b+m,B:b,R:r,F:f,G:g})
r = i+j+k
assert zero(r+l,r,i,j)  # arbitrary composition when R<=B
assert zero(i+j,2*(i+j),i,j)  # when R=2B, H<=B and R+F+G<=3B force F+G=B
b = 2+i+j
r = b+1+i
for f,g in [(0,b),(1,b-1),(2,b-2),(0,b-1)]:
    assert zero(b,r,f,g)
print("E=0: r<=b gives binomial(r+2,2); b<r<2b has four distinct witnesses;"
      " r=2b gives b+1. Only r=1 (triangular) or (b,r)=(2,4) (linear) has c1=3.")

# One excess: exactly one of u,v,t,z is 1. Its h can be 0, or also 1
# when d>=1; h6 is then fixed. The 4-count constraints do not involve h.
directions = [(1,0,0),(0,1,0),(0,0,1),(0,0,0)]
def one(p,q,b,r,direction,f,g):
    U,V,T = direction
    return {P:p,Q:q,B:b,E:1,R:r,u:U,v:V,t:T,F:f,G:g}
for small in (True,False):
    if small:
        r,b = 1+i,1+i+j
    else:
        b = 1+i+j
        r = b+1+i
    for at,direction in enumerate(directions):
        f = int(at==0)
        g = int(at==1) if small else r-b-f
        assert ok(one(b+l,b+m,b,r,direction,f,g))
print("E=1, r>=1: all four deficit positions have a witness for all p,q,b.")

for pbig in (False,True):
    for qbig in (False,True):
        b = 1+i
        p = b+(1+j if pbig else 0)
        q = b+(1+k if qbig else 0)
        valid = []
        for at,direction in enumerate(directions):
            sub = one(p,q,b,0,direction,0,0)
            if ok(sub):
                valid.append(at+3)
            else:
                assert any(S.expand(S.sympify(e).xreplace(sub))==-1 for e in four)
        print("E=1, r=0, p>b:",pbig,"q>b:",qbig,"permitted deficit rows:",valid)

# The only c1=3 one-excess chamber is p>b=q, d=r=0.
# At every scale F=G=H=0 and Q-B-v+G>=0 forces v=0; the other
# three deficits constitute an arbitrary weak composition of M.
M = i+j+k
b = M+l
assert ok({P:b+M+m,Q:b,B:b,E:M,R:0,u:i,v:0,t:j,F:0,G:0})
print("E=1 survivor: p>b=q and d=r=0, c(M)=binomial(M+2,2).",flush=True)
```
