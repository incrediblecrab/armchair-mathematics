```python
from math import comb, lcm
from fractions import Fraction
from itertools import product
import sympy as sp

def H(j, d):
    return sum((-1)**i * comb(d,i)*comb(15-d,j-i)
               for i in range(min(j,d)+1) if j-i<=15-d)
M = sp.Matrix([[H(j,d) for d in (1,3,5,7)] for j in range(8)])
A = M[:4,:].inv()
R = A[:1,:].col_join(M[4:,:]*A)
D = lcm(*(int(x.q) for x in R))
rows = [[int(D*x) for x in R.row(j)] for j in range(5)]
print("rows for L,H4,H5,H6,H7 with common denominator", D, rows)
for u in (-1,1):
    for mode in ("shell bounds only", "C5 divisibility", "C5 and fixed-point sign"):
        def ok(j,h):
            c=comb(15,j)
            if abs(h)>c or (h-c)%2: return False
            if mode=="shell bounds only": return True
            if j==5 and mode=="C5 divisibility": return True
            return (h-(u if j==5 else 0))%5==0
        opts=[[h for h in range(-comb(15,j),comb(15,j)+1,2) if ok(j,h)]
              for j in (1,2,3)]
        cuts=[0]*5
        best=None
        witness=None
        for a,b in product(opts[0],opts[1]):
            base=[r[0]*u+r[1]*a+r[2]*b for r in rows]
            for c in opts[2]:
                t=base[0]+rows[0][3]*c
                win=t>0 and t*t>7*D*D
                cuts[0]+=win
                tail=[]
                for k in range(1,5):
                    s=base[k]+rows[k][3]*c
                    if s%D or not ok(k+3,s//D): break
                    tail.append(s//D)
                    cuts[k]+=win
                else:
                    if best is None or t>best:
                        best=t
                        witness=(u,a,b,c,*tail)
        print(u,mode,"target survivors after each cut",cuts,
              "max",Fraction(best,D) if best is not None else None,"at",witness)
```
