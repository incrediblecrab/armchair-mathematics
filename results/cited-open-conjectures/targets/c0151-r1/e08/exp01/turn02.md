```python
from fractions import Fraction as Q
from itertools import combinations
import sympy as sp

# Check the graph that defeated every partition against (3) itself.
def joined(u,v):
    return int(u != v and ((min(u,v)<6 and u//3 != v//3)
                           or (min(u,v)>=6 and abs(u-v) in (1,4))))
A = sp.Matrix(11,11,joined)
x = sp.symbols("x")
print("11-vertex characteristic polynomial:",sp.factor(A.charpoly(x).as_expr()))
print("maximum clique:",max(len(s) for k in range(12) for s in combinations(range(11),k)
                            if all(A[i,j] for i,j in combinations(s,2))))

# Universal stability calculation, with n normalized to 1.
# For the max-cut partition, F<=D, S=sum(p_i-1/4)^2<=2D initially.
# Every internal edge uv has a part where |N(u) intersect N(v)|<=sqrt(F):
# otherwise a random transversal of the three common neighborhoods can
# avoid all F missing edges. Thus (p_min-sqrt(F))*I<=4*F^(3/2)
# once max internal degree <=2*sqrt(F).
h = Q(1,80)  # sqrt(D)/n
assert Q(5,4)**2 >= Q(3,4)*2
r0 = 4*h/(Q(1,4)-Q(5,4)*h-h)
assert r0 < Q(1,4)
# Hence S+3F/2<=D. By Cauchy, 24 sqrt(F)+sqrt(3S/4)<=20 sqrt(D).
assert 24**2*Q(2,3)+Q(3,4) <= 20**2 and 20*h==Q(1,4)
r1 = Q(4,23)
assert Q(7,8)**2 >= Q(3,4)
pmin,pmax = Q(1,4)-Q(7,8)*h,Q(1,4)+Q(7,8)*h
amin = pmin/(Q(3,4)+pmin)
amax = pmax/(Q(3,4)-h*h+pmax)
assert amin >= Q(6,25) and amax<=Q(13,50)
blo = (1-Q(13,50))**2/Q(3,4)
bhi = (1-Q(6,25))**2/(1-Q(13,50))
margin = (4*blo-2)-(2+4*bhi)*r1
assert margin>0
print("universal c, initial/final I/F upper bounds, final margin per F:",
      h*h,r0,r1,margin)

# All two-level integer blow-ups with the four large cells forming a clique.
def edge(i,j):
    return 3 <= (i-j)%14 <= 11
cliques = [s for s in combinations(range(14),4) if all(edge(i,j) for i,j in combinations(s,2))]
def orbit(s):
    return {tuple(sorted((d*i+a)%14 for i in s)) for d in (-1,1) for a in range(14)}
reps = sorted({min(orbit(s)) for s in cliques})
t=sp.symbols('t', integer=True, positive=True)
for s in reps:
    w = [t if i in s else 1 for i in range(14)]
    n=sum(w)
    T=2*sum(w[i]*w[j] for i,j in combinations(range(14),2) if edge(i,j))
    D=sp.expand(3*n*n/4-T)
    for cuts in combinations(range(14),4):
        parts=[[(a+j)%14 for j in range((b-a)%14)]
               for a,b in zip(cuts,cuts[1:]+cuts[:1])]
        if sorted(map(len,parts)) != [3,3,4,4]: continue
        if not all(len(set(p[1:-1])&set(s))==1 for p in parts): continue
        I=sum(w[i]*w[j] for p in parts for i,j in combinations(p,2) if edge(i,j))
        F=sum(w[i]*w[j] for p,q in combinations(parts,2) for i in p for j in q if not edge(i,j))
        print("anchors, orbit size, arc starts, D, I, F:",s,len(orbit(s)),cuts,D,I,sp.expand(F))
        assert D==12*t+9 and I==2 and sp.expand(F)==6*t+6
        break
    else: raise AssertionError(s)
print("number of anchored cliques:",len(cliques))
# For all t>=2 the two sizes t+2,t+3 are within [2n/9,5n/18].
# Bound a_i using rho >= 3n/4 - 1/n and rho <= 3n/4.
pmin,pmax = Q(2,9),Q(5,18)
amin=pmin/(Q(3,4)+pmin)
amax=pmax/(Q(3,4)-Q(1,18**2)+pmax)
blo=(1-amax)**2/Q(3,4)
bhi=(1-amin)**2/(1-amax)
print("anchored family: uniform lower/upper b bounds:",blo,bhi)
assert blo>=Q(2,3) and bhi<=1
print("gap t endpoints for 1/6400 < (12t+9)/(4t+10)^2 < 3/64:",
      [f(z for z in range(1,20000) if Q(1,6400)<Q(12*z+9,(4*z+10)**2)<Q(3,64))
       for f in (min,max)])
```
