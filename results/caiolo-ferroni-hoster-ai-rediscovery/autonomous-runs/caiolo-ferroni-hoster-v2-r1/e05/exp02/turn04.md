```python
import sympy as s
from functools import cache
from math import prod

q,p=s.symbols('q p')
@cache
def gb(n,k):
    if not 0<=k<=n: return 0
    if k==0: return 1
    return s.expand(gb(n-1,k-1)+q**k*gb(n-1,k))
def ranks(mask): return [r for r in range(1,5) if mask & (1<<(r-1))]
def above(j,mask):
    rs=ranks(mask)
    return prod(gb(5-a,b-a) for a,b in zip([j]+rs,rs))
def h(i,j): return (-1)**((i^j).bit_count()) if i&j==j else 0
def weight(t):
    return s.expand((q-1)*sum(h(i,t) for i in [11,13,14])-2*h(15,t)-(q-1)**2*h(10,t))

# Assign every lost flag of an initially point-thinned PG to its FIRST
# unspanned nonpoint flat. All prescribed ranks above it remain unrestricted.
# y_{j,V} is the multiplicity of spanned lower flags of type V inside
# this particular unspanned rank-j space. Its retained points have span
# of rank <= j-1, all those lower flags lie in that same span.
total={}
for j in (2,3,4):
    bit=1<<(j-1)
    co={}
    for v in range(bit):
        co[v]=s.factor(sum(weight(bit|v|w)*above(j,w)
                           for w in range(0,16,2*bit)))
    total[j]=co
    print("loss per unspanned rank",j,[(ranks(v),c) for v,c in co.items()])
    for d in range(j):
        # If retained span has exactly rank d, its rank-d flat is unique;
        # remove ranks>d, identify lower flags with or without that top.
        b=1<<(d-1) if d else 0
        collapsed={v: s.factor(co[v]+co[v|b]) if d else co[0]
                   for v in range(max(b,1))}
        print("  actual span",d,[(ranks(v),c) for v,c in collapsed.items() if c!=0])

# Exact finite-population Cantelli bound, if useful for upper-bounding
# the surviving loss. n=[5]_q, t=[j]_q, population retained count pn.
# Var(Z)=p(1-p)t(n-t)/(n-1), a hyperplane contains h=[j-1]_q points.
for j in (2,3,4):
    n,t,g=gb(5,1),gb(j,1),gb(j-1,1)
    var=p*(1-p)*t*(n-t)/(n-1)
    print("rank",j,"variance factor",s.factor(var/(p*(1-p)*t)))
```
