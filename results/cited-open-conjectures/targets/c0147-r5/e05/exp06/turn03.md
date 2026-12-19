```python
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

R,q,z = ring("q,z", sp.ZZ)
def br(d):
    assert d >= 1
    return sum((q**i for i in range(d)), R.zero)
def lin(t):
    return 1-z*q**(13+t)   # z=q^(m-13); (1-q)[m+t]
def prod(fs):
    a=R.one
    for f in fs: a*=f
    return a

# H = F / (q^(m-5) product_c [arm+2leg+1]), for m>=13.
# Two remaining variables have weights a,b; remove c entries first.
summands=[]
for sign,c,b,t1,t2,k in [(1,1,10,9,2,8),(-1,4,10,9,5,5),
                          (-1,2,9,10,1,8),(1,5,9,10,4,5)]:
    for i in range(c+1):
        j=c-i
        if b<10-j: continue
        top=Counter([t1,t2,-7-i,-5+j,5-i,3-i-b])
        bot=Counter([-5,7,-5-i+j,-7-i+j])
        common=top & bot
        top-=common
        bot-=common
        const=sign*prod(br(d) for d in (k,i+1,j+1,11-j,1+b-10+j))
        summands.append((top,bot,const))
den=Counter()
for t,b,c in summands: den |= b
num=sum((c*prod(lin(d) for d in (t+den-b).elements())
         for t,b,c in summands),R.zero)
# H=num/((1-q)^2 [13] prod lin(d)). Cancel linear factors exactly.
for t in list(den):
    while den[t] and not num.rem(lin(t)):
        num=num.exquo(lin(t)); den[t]-=1
den=+den
print("branch terms",len(summands),"remaining linear denominator",sorted(den.elements()),flush=True)
q0=min(i for i,j in num); z0=min(j for i,j in num)
num=num.exquo(q**q0*z**z0)
# Separate q-only content before analyzing the variable factor.
Q=sp.Symbol("Q")
slices=[sp.Poly.from_dict({(i,):int(v) for (i,k),v in num.items() if k==j},Q,domain=sp.ZZ)
        for j in range(1+max(j for i,j in num))]
content=sp.gcd_list(slices)
if content.eval(0)<0: content=-content
slices=[p.exquo(content) for p in slices]
print("monomial q,z",q0,z0,"q-content",sp.factor(content.as_expr()),flush=True)
for j,p in enumerate(slices):
    print("z-degree",j,"slice",sp.factor(p.as_expr()),flush=True)
print("remaining full factorization",sp.factor(sum(p.as_expr()*sp.Symbol("Z")**j
                                                    for j,p in enumerate(slices))),flush=True)
```
