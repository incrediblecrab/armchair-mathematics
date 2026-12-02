```python
from fractions import Fraction as Q
from itertools import combinations
import sympy as sp

x,t=sp.symbols("x t")
E=lambda i,j: (i//3!=j//3 if min(i,j)<6 else abs(i-j) in (1,4))
A=sp.Matrix([[int(i!=j and E(i,j)) for j in range(11)] for i in range(11)])
print("11-vertex charpoly:",sp.factor(A.charpoly(x).as_expr()))
print("omega:",max(k for k in range(12) for s in combinations(range(11),k)
                   if all(A[i,j] for i,j in combinations(s,2))))

# In a maximum four-cut let S=sum(p_i-1/4)^2, n normalized to 1.
# Peeling nonneighbors of a max-degree pivot gives 2I_peel<=F_peel
# and hence I<=D/2. Thus F<=D, S<=2D. Each vertex of internal
# degree d has >=d neighbors in every part. A transversal K4 among
# them is forbidden, so d*d<=F by the union bound. Similarly every
# internal edge has <=sqrt(F) common neighbors in some other part.
# Charging missing incidences yields (p_min-sqrt(F))*I<=2*F^(3/2).
h=Q(1,42)
r0=2*h/(Q(1,4)-Q(5,4)*h-h)
assert r0<=Q(1,4) and Q(5,4)**2>=Q(3,2)
# D>=S+3F/2 now. Cauchy gives p_min >= (1+2/r)*sqrt(F).
r=Q(17,100)
assert (Q(3,4)+Q(2,3)*(1+2/r)**2)*h*h<=Q(1,16)
p0,p1=Q(1,4)-Q(7,8)*h,Q(1,4)+Q(7,8)*h
al,ah=p0/(Q(3,4)+p0),p1/(Q(3,4)-h*h+p1)
eps=max(Q(1,4)-al,ah-Q(1,4))
bl,bh=(1-ah)**2/Q(3,4),(1-al)**2/(Q(3,4)-4*eps**2)
margin=(4*bl-2)-(2+4*bh)*r
print("c, first and refined I/F, b interval, net saving/F:",
      h*h,r0,r,(bl,bh),margin)
assert margin>0

def edge(i,j): return 3<=(i-j)%14<=11
cliques=[s for s in combinations(range(14),4)
         if all(edge(i,j) for i,j in combinations(s,2))]
def orbit(s):
    return {tuple(sorted((d*i+a)%14 for i in s)) for d in (-1,1) for a in range(14)}
reps=sorted({min(orbit(s)) for s in cliques})
for s in reps:
    w=[t if i in s else 1 for i in range(14)]
    n=sum(w)
    T=2*sum(w[i]*w[j] for i,j in combinations(range(14),2) if edge(i,j))
    D=sp.expand(3*n*n/4-T)
    for cuts in combinations(range(14),4):
        parts=[[(a+j)%14 for j in range((b-a)%14)]
               for a,b in zip(cuts,cuts[1:]+cuts[:1])]
        if sorted(map(len,parts))!=[3,3,4,4]: continue
        if not all(len(set(p[1:-1])&set(s))==1 for p in parts): continue
        I=sum(w[i]*w[j] for p in parts for i,j in combinations(p,2) if edge(i,j))
        F=sp.expand(sum(w[i]*w[j] for p,q in combinations(parts,2)
                        for i in p for j in q if not edge(i,j)))
        print("anchors, orbit size, arc starts, D, I, F:",s,len(orbit(s)),cuts,D,I,F)
        assert D==12*t+9 and I==2 and F==6*t+6
        break
    else: raise AssertionError(s)
print("number of anchored cliques:",len(cliques))
# For t>=2 the two sizes t+2,t+3 lie in [2n/9,5n/18], S=1/n^2.
p0,p1=Q(2,9),Q(5,18)
al=p0/(Q(3,4)+p0)
ah=p1/(Q(3,4)-Q(1,18**2)+p1)
bl,bh=(1-ah)**2/Q(3,4),(1-al)**2/(1-ah)
print("family b bounds:",bl,bh)
assert bl>=Q(2,3) and bh<=1
inside=[z for z in range(1,4001) if h*h<Q(12*z+9,(4*z+10)**2)<Q(3,64)]
print("gap t endpoints:",min(inside),max(inside))
```
