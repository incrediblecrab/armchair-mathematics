```python
from math import comb
from itertools import permutations
import sympy as sp

# Test the coatom decomposition on the rank-6 paving matroid of the
# Steiner system S(5,8,24). Its 759 hyperplanes all have size 8.
r,n,s=6,24,8
m=comb(n,r-1)//comb(s,r-1)
c=[m*comb(s-1-k,r-2-k)-comb(n-1-k,r-2-k) for k in range(r-1)]
g=[0]*((r-1)//2+1)
for w in permutations(range(r-1)):
    D={i for i in range(len(w)-1) if w[i]>w[i+1]}
    if all(i+1 not in D for i in D):
        g[len(D)]+=c[w[0]]
x=sp.Symbol("x")
h=sum(a*x**i*(1+x)**(r-1-2*i) for i,a in enumerate(g)).expand()
# Independent computation: proper flats through rank 4 are Boolean;
# the intervals below the octads are U_{5,8}.
def FH(lo,d):
    f=sum((-1)**(d-j+1)*v*p*sum(x**i for i in range(d-j+1)) for j,v,p in lo)
    h=sum((-1)**(d-j+1)*v*p*sum(x**i for i in range(d-j)) for j,v,p in lo)
    return sp.expand(f),sp.expand(h)
b=[1]
for j in range(1,5):
    b.append(FH([(i,comb(j,i),b[i]) for i in range(j)],j)[0])
octad=FH([(i,comb(s,i),b[i]) for i in range(5)],5)[0]
h2=FH([(i,comb(n,i),b[i]) for i in range(5)]+[(5,m,octad)],6)[1]
print("octads",m,"weights",c,"gamma",g,"H*",h,"independent agreement",h==h2)
```

