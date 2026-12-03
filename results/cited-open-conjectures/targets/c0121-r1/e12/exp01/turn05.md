```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb

T = ((0,2),(0,3),(0,4),(4,6),(0,6),(0,7),(0,8),(0,9))
zero = (0,)*8
def mon(**kw):
    names = ("x2","x3","L","y","R","x7","x8","x9")
    return tuple(kw.get(k,0) for k in names)
def shift(P,e):
    return {tuple(i+j for i,j in zip(x,e)):v for x,v in P.items()}
def mul(P,Q):
    out = Counter()
    for x,v in P.items():
        out.update({y:v*w for y,w in shift(Q,x).items()})
    return out
@cache
def p(i,j):
    if i>j:
        return p(j,i)
    if j==i+1 or (i,j)==(0,10):
        return {zero:1}
    if (i,j) in T:
        return {tuple(int(t==(i,j)) for t in T):1}
    k,(l,h) = next((k,(l,h)) for k,(l,h) in enumerate(T) if i<l<j<h or l<i<h<j)
    P = mul(p(i,l),p(j,h)) + mul(p(i,h),p(j,l))
    return shift(P,tuple(-int(t==k) for t in range(8)))
def face(P,score):
    best = max(map(score,P))
    return {e:v for e,v in P.items() if score(e)==best}

P = [p(*ij) for ij in ((2,5),(5,10),(2,10),(1,10))]
V = {mon(R=-1,x7=-1):1,mon(x7=-1,x8=-1):1,
     mon(x8=-1,x9=-1):1,mon(x9=-1):1}
U = dict(V)
U[mon(y=1,L=-1,R=-1)] = 1

# These exact lexicographic faces multiply without losing any contributions.
division_score = lambda e: (e[0], e[1], -(e[2]+e[3]))
assert [face(g,division_score) for g in P] == [
    {mon(x2=1,L=-1):1},shift(V,mon(R=1,y=-1)),shift(U,mon(x2=1)),U]

all_score = lambda e: (-e[3],-e[7],-e[0],e[4])
E = {mon(x9=-1):1,mon(x8=-1,x9=-1):1}
assert [face(g,all_score) for g in P] == [
    {mon(x3=-1,y=-1,R=1):1},shift(E,mon(R=1,y=-1)),shift(E,mon(x2=1)),E]

# Independently recover the full row attaining the overall minimum. The
# nonconstant compressed directions already have ratios >=1+2/m (turn 3).
# When the compressed direction is constant, x8 or R varies, moving one
# unit between two tail cells whose sum is at most Bmax=b+c+d.
for m in (2,4,8,16):
    for a,b,c,d in ((m,m+1,2*m,1),(m+1,m,2*m,m)):
        Bmax,N = b+c+d,a+b
        poly = {zero:1}
        for g,n in zip(P,(a,b,c,d)):
            for _ in range(n):
                poly = mul(poly,face(g,all_score))
        assert poly == {mon(x2=c,x3=-a,y=-N,R=N,x8=-i,x9=-Bmax):comb(Bmax,i)
                        for i in range(Bmax+1)}
        i = Bmax//2
        ratio = Fraction(comb(Bmax,i)**2,comb(Bmax,i-1)*comb(Bmax,i+1))
        assert ratio < 1+Fraction(2,m)
        print("powers",(a,b,c,d),"sharp all-axis ratio",ratio,
              "attained on binomial row of degree",Bmax)

# For the large division witness, on division_score's face taking y^1
# forces b+1 of the c+d copies of U to supply y/(LR). Only V remains.
a,b,c,d = 17,16,32,16
B = c+d-1
Vtail = {e[4:]:v for e,v in V.items()}
poly = {(0,)*4:1}
for _ in range(B):
    poly = mul(poly,Vtail)
row = {v-1:comb(c+d,b+1)*w for (v,e7,e8,e9),w in poly.items()
       if (e7,e8,e9)==(-23,-24,-24)}
K = comb(48,17)*comb(47,23)
assert row == {-1-j:K*comb(23,j)*comb(24,j+1) for j in range(24)}
triple = [row[v] for v in (-13,-12,-11)]
print("positive-layer Ptolemy face certificate: scale",K,
      "actual coefficients at R^(-13,-12,-11)",triple,
      "midpoint ratio",Fraction(triple[1]**2,triple[0]*triple[2]))
```
