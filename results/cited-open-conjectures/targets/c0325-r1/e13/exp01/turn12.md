```python
from itertools import product
import sympy as s

# Independent polynomial certificates for the eight last branches of type 0.
# Use the actual pair determinants, not a second call to the real solver.
v2,v3,v4,v5,m = s.symbols("v2 v3 v4 v5 m")
V = (0,1,v2,v3,v4,v5)
g2,g3,g4,g5,z = s.symbols("g2 g3 g4 g5 z")
g = (g2,g3,g4,g5)
positive_chart = {V[j]:1+sum(g[:j-1]) for j in range(2,6)}
positive_chart[m] = z/(1+z)

def minor(cols,k,l,c):
    def point(j):
        a = V[cols[j]]
        return a,(m if j>=5 else 1)*(a-V[j%5+1])
    a,y = point(k); b,w = point(l)
    if c < 6: return s.expand(y*(b-V[c])-w*(a-V[c]))
    return s.expand(y-w-(0,1,m)[c-6]*(a-b))

def check_sign(F):
    num,den = s.cancel(F.subs(positive_chart, simultaneous=True)).as_numer_denom()
    for expr in (num,den):
        coeff = s.Poly(expr,*g,z).coeffs()
        assert all(c>0 for c in coeff) or all(c<0 for c in coeff), (F,expr)
    return len(s.Poly(num,*g,z).terms())

# A uses only two of the three clauses printed by the real solver.
cases=[
("A",(0,1,2,2,4,0,1,2,1,3),((0,4,(8,)),(0,6,(3,5,6)))),
("B",(0,1,2,3,3,0,1,2,1,2),((0,3,(6,)),(0,4,(8,)))),
("C",(0,1,2,3,4,0,1,1,3,2),((0,3,(5,)),(0,8,(6,)))),
("A",(0,1,2,3,4,0,1,2,1,2),((0,4,(8,)),(0,6,(3,4,5,6)))),
("D",(0,1,2,3,4,0,1,2,1,2),((0,3,(5,)),(2,3,(8,)),(2,5,(5,)))),
("E",(0,1,2,3,4,0,1,2,1,3),((0,9,(4,)),(3,5,(5,)))),
("C",(0,1,2,3,4,0,1,2,1,3),((0,2,(5,)),(0,7,(6,)))),
("C",(0,1,2,3,4,0,1,2,3,2),((0,3,(5,)),(0,8,(6,))))]

total=0
for j,(kind,cols,clauses) in enumerate(cases,1):
    for cs in product(*(allowed for k,l,allowed in clauses)):
        f=[minor(cols,k,l,c) for (k,l,_),c in zip(clauses,cs)]
        if kind in ("A","E"):
            F=s.resultant(f[0],f[1],m)
        elif kind=="B":
            F=f[1]-f[0]
        elif kind=="C":
            F=-m*f[0]-v5*f[1]
        else:
            F=s.resultant(s.resultant(f[0],f[1],v4),f[2],v3)
        n=check_sign(F)
        total+=1
        print("branch",j,"center choices",cs,"necessary zero",s.factor(F),
              "same-sign numerator terms",n)
print("branches",len(cases),"disjuncts independently contradicted",total)
```
