```python
from math import comb
import sympy as s
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,k,j):
    return sum((-1)**i*C(j,i)*C(n-j,k-i) for i in range(k+1))
kl=[(k,l) for k in range(4) for l in range(6-k) if (k+l)%2]
a,b,c=s.symbols("a b c")
neg={(0,0):0,(1,0):a,(0,1):3-a,(2,0):b,(1,1):c,(0,2):9-b-c,
     (3,0):1,(2,1):0,(1,2):0,(0,3):0,(3,1):0,(2,2):0,(1,3):0,(0,4):9}
W=s.symbols('w:'+str(len(kl)))
def M(i,j):
    return sum(w*K(3,i,k)*K(9,j,l) for w,(k,l) in zip(W,kl))
eq=[M(i,j)-C(3,i)*C(9,j)+2*v for (i,j),v in neg.items()]
sol=s.linsolve(eq,(*W,a,b,c))
print("solution",sol)
if sol:
    sub=dict(zip((*W,a,b,c),next(iter(sol))))
    B={(i,j):s.expand((C(3,i)*C(9,j)-M(i,j).subs(sub))/2) for i in range(4) for j in range(10)}
    print("counts",[(i,[B[i,j] for j in range(6)]) for i in range(4)])
    valid=[]
    for A in range(4):
        for D in range(4):
            for E in range(10-D):
                t={a:A,b:D,c:E}
                if all((t[v]-sub[v]).subs(t)==0 for v in (a,b,c)) and all((z:=B[i,j].subs(t)).is_Integer and 0<=z<=C(3,i)*C(9,j) for i,j in B):
                    valid.append((A,D,E))
    print("feasible (negative T singles, TT pairs, TO pairs)",valid)
```
