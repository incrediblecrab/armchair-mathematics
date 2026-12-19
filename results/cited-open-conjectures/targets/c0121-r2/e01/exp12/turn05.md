```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial
import sympy as sp

x1,x2,x3,x4,x5,x6,x7 = sp.symbols("x1:8")
T = {(1,3):x1,(0,3):x2,(0,4):x3,(4,8):x4,(5,8):x5,(5,7):x6,(0,8):x7}
@cache
def pto(a,b):
    if a>b:
        return pto(b,a)
    if b==a+1 or (a,b)==(0,9):
        return 1
    if (a,b) in T:
        return T[a,b]
    for (c,d),v in T.items():
        if a<c<b<d or c<a<d<b:
            return (pto(a,c)*pto(b,d)+pto(a,d)*pto(b,c))/v
    raise AssertionError((a,b))

A=(1+x2)/x1
C=(A+x3)/x2
E=(1+x5)/x6
F=(E+x4)/x5
colors=((C*E,A*F,C*F),(A,A,C),(E,E,F),(C*x5,A,C))
for arc,row,den in zip(((2,6),(2,9),(6,9),(2,5)),colors,(x3*x4,x3*x7,x4*x7,x3*x4)):
    assert sp.cancel(den*pto(*arc)-sum(v*f for v,f in zip((x3,x4,x7),row)))==0
print("Four three-color formulas verified symbolically by Ptolemy.",flush=True)

# For fixed U,V,W, the hit polynomial G(z,X)=sum z^i X^(R-f)
# is a specialized multivariate Ferrers permanent. Compute the permanent
# by subset DP on labeled columns (distinct even for equal colors).
def ferrers(p,u,v,w):
    r,s,t,d=p
    rows='S'*s+'R'*r+'D'*d+'T'*t
    cols='U'*u+'V'*v+'W'*w
    heights={'U':s,'V':s+r+d,'W':len(rows)}
    H={0:Counter({(0,0):1})}
    for l,row in enumerate(rows):
        K=defaultdict(Counter)
        for mask,poly in H.items():
            for j,col in enumerate(cols):
                if mask>>j&1:
                    continue
                hit=l<heights[col]
                di=int(hit and col!='W')
                dJ=int(not hit and row in 'RT')
                out=K[mask|1<<j]
                for (i,J),n in poly.items():
                    out[i+di,J+dJ]+=n
        H=K
    div=factorial(u)*factorial(v)*factorial(w)
    G=H[(1<<len(rows))-1]
    assert all(n%div==0 for n in G.values())
    return {k:n//div for k,n in G.items()}

# Independent coefficient array in (U,V,b,i) made with the original
# mark-eligible color terms, rather than via the permanent.
groups=(
    ((1,0,0,0),(0,1,0,1),(0,1,1,1),(0,0,0,0),(0,0,1,0)),
    ((1,0,0,1),(0,1,0,1),(0,0,0,0)),
    ((1,0,0,0),(0,1,0,0),(0,0,0,0),(0,0,1,0)),
    ((1,0,0,0),(0,1,0,1),(0,0,0,0)),
)
def direct(p):
    H=Counter({(0,0,0,0):1})
    for n,terms in zip(p,groups):
        for _ in range(n):
            K=Counter()
            for (u,v,b,i),m in H.items():
                for x,y,z,k in terms:
                    K[u+x,v+y,b+z,i+k]+=m
            H=K
    return H

powers=[p for p in product(range(7),repeat=4) if sum(p)<=6]
powers += [(4,2,1,1),(3,1,3,1),(2,2,2,2)]
tot=profiles=0
for p in powers:
    H=direct(p)
    N=sum(p)
    R=p[0]+p[2]
    out=Counter()
    for u in range(N+1):
        for v in range(N-u+1):
            G=ferrers(p,u,v,N-u-v)
            tot+=1
            for (i,J),m in G.items():
                for b in range(R-J+1):
                    out[u,v,b,i]+=m*comb(R-J,b)
    assert H==out,p
    profiles+=len({k[:3] for k in H})
    if p in [(4,2,1,1),(3,1,3,1)]:
        print("powers",p,"U,V,W=(3,3,2) permanent G as {(i,J):count}:",
              dict(sorted(ferrers(p,3,3,2).items())))
        for b in (0,1):
            print("  b =",b,"exact coefficients by i:",
                  [out[3,3,b,i] for i in range(p[0]+p[1]+p[3]+1)])
print("Ferrers permanent and reversed-binomial extraction verified:",
      len(powers),"powers,",tot,"literal permanents,",profiles,"nonempty profiles.")
```
