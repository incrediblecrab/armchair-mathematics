```python
from functools import cache
from math import prod
from fractions import Fraction
import sympy as sp

@cache
def gaussian(q,n,d):
    d=min(d,n-d)
    return prod(q**(n-h)-1 for h in range(d))//prod(q**(h+1)-1 for h in range(d))

def gamma(q,a,b):
    types=[]
    for i in (0,1,a):
        for j in range(4-min(2,i)):
            for k in range(3):
                types.append((min(2,i)+j+k,i,j,k))
    types.extend((4+k,a,b,k) for k in range(2))
    chains=[]
    f=[0]*32
    for R,I,J,K in sorted(types):
        c={}
        if not R:
            c[0]=1
        else:
            bit=1<<(R-1)
            for r,i,j,k,p in chains:
                if r>=R or i>I or j>J or k>K:
                    continue
                m=gaussian(q,a-i,I-i)*gaussian(q,b-j,J-j)*gaussian(q,2-k,K-k)
                m*=q**((a-I)*(J-j)+(a+b-I-J)*(K-k))
                for s,v in p.items():
                    c[s|bit]=c.get(s|bit,0)+m*v
        for s,v in c.items():
            f[s]+=v
        chains.append((R,I,J,K,c))
    for bit in (1,2,4,8,16):
        for s in range(32):
            if s&bit:
                f[s]-=f[s^bit]
    assert min(f)>=0
    return tuple(sum(f[31^s] for s in range(16)
                     if not (s&(s<<1)) and s.bit_count()==d) for d in range(3))

u,v=sp.symbols("u v")
def fit(q):
    nodes=[q**h-1 for h in range(6)]
    V=sp.Matrix([[x**i for i in range(6)] for x in nodes]).inv()
    data=[[gamma(q,3+i,3+j) for j in range(6)] for i in range(6)]
    gs=[]
    for k in range(3):
        C=V*sp.Matrix([[g[k] for g in row] for row in data])*V.T
        gs.append(sp.Poly.from_dict({(i,j):C[i,j] for i in range(6) for j in range(6) if C[i,j]},(u,v)))
    for a,b in [(9,13),(16,10),(4,30),(25,3)]:
        assert tuple(g.eval({u:q**(a-3)-1,v:q**(b-3)-1}) for g in gs)==gamma(q,a,b)
    return gs

for q in (2,3,4,5,7,8,11,16,31,64):
    A,B,C=fit(q)
    D=B*B-4*A*C
    a,b,c=gamma(q,3,3)
    print("q",q,"degrees",D.degree_list(),"D shifted signs (+,-,0)",
          (sum(d>0 for d in map(Fraction,D.coeffs())),sum(d<0 for d in map(Fraction,D.coeffs())),
           (D.degree(u)+1)*(D.degree(v)+1)-len(D.terms())),
          "constant ratio D/B^2",str(Fraction(b*b-4*a*c,b*b)) if q<=3 else "positive" if b*b>4*a*c else "not positive",
          flush=True)
    if q==2:
        print("gamma(2,3,3)",(a,b,c),"D",b*b-4*a*c)
        print("gamma degrees and common factor", [g.degree_list() for g in (A,B,C)],sp.factor(sp.gcd(A,sp.gcd(B,C)).as_expr()))
        print("ratios at grid corners",[(i,j,str(Fraction(y*y-4*x*z,y*y))) for i,j in [(3,12),(12,3),(12,12)] for x,y,z in [gamma(q,i,j)]])
```
