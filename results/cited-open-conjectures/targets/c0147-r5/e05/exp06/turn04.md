```python
from collections import Counter
from functools import reduce
from itertools import product
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R,q,z = ring("q,z", sp.ZZ)
Q = sp.Symbol("Q")
def mul(fs):
    a=R.one
    for f in fs: a*=f
    return a
def br(d):
    assert d>=1
    return sum((q**i for i in range(d)), R.zero)
def lin(t):
    return 1-z*q**(13+t)

terms=[]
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
        const=sign*mul(br(d) for d in (k,i+1,j+1,11-j,1+b-10+j))
        terms.append((top,bot,const))
den=Counter()
for t,b,c in terms: den |= b
num=sum((c*mul(lin(d) for d in (t+den-b).elements())
         for t,b,c in terms),R.zero)
for t in list(den):
    while den[t] and not num.rem(lin(t)):
        num=num.exquo(lin(t)); den[t]-=1
assert sorted((+den).elements())==[-5,7]
# After omitting [m-5],[m+7],[13] from c'_mu/(1-q)^n,
# the proposed remaining factor is q^(m-5) num(q,q^(m-13))/(1-q)^4.
def residual_cells(m):
    mu=(2*m-2,m+6,m-4)
    fac=Counter(w-j+1+2*sum(v>=j for v in mu[i+1:])
                for i,w in enumerate(mu) for j in range(1,w+1))
    omit=Counter([m-5,m+7,13])
    assert fac>=omit
    return fac-omit
for m,mid in [(13,257438185547536194546762614914527164891878378216722),
              (20,86923616195724535634785061428885936796619768048646664801710389538335573152071863637448408)]:
    D=3*m*m+6*m+24  # recompute below from the original c_mu
    mu=(2*m-2,m+6,m-4)
    D=sum(w-j+1+2*sum(v>=j for v in mu[i+1:]) for i,w in enumerate(mu) for j in range(1,w+1))
    L=D//2
    g=[0]*(L+1)
    for (i,j),v in num.items():
        d=m-5+i+j*(m-13)
        if d<=L: g[d]+=int(v)
    fac=residual_cells(m)
    fac[1]-=sum(fac.values())+4
    for e,v in fac.items():
        for _ in range(max(v,0)):
            for d in range(L,e-1,-1): g[d]-=g[d-e]
        for _ in range(max(-v,0)):
            for d in range(e,L+1): g[d]+=g[d-e]
    print("symbolic center check",m,g[L],g[L]==mid,flush=True)
    assert g[L]==mid

q0=min(i for i,j in num)
z0=min(j for i,j in num)
red=num.exquo(q**q0*z**z0)
slices=[sp.Poly.from_dict({(i,):int(v) for (i,k),v in red.items() if k==j},Q,domain=sp.ZZ)
        for j in range(1+max(j for i,j in red))]
content=reduce(lambda a,b:a.gcd(b),slices)
if content.eval(0)<0: content=-content
print("branch terms",len(terms),"q0,z0",q0,z0,"q-content",sp.factor(content.as_expr()),flush=True)
for j,p in enumerate(slices):
    print("slice",j,sp.factor(p.exquo(content).as_expr()),flush=True)

# Exact positivity certificate attempt: use the basis Z^(s-j)(1-Z)^j
# after specializing z=q^(anchor-13)*Z.
s=len(slices)-1
one_minus=sp.Poly(1-Q,Q,domain=sp.ZZ)
for anchor in [13,14,16,20,25,32,48]:
    out=[]
    for j in range(s+1):
        B=sum((p.shift(0)*sp.Poly(Q**((anchor-13)*i),Q)*comb(s-i,j)
               for i,p in enumerate(slices) if s-i>=j),sp.Poly(0,Q,domain=sp.ZZ))
        quo,rem=B.div(one_minus**max(4-j,0))
        if not rem.is_zero:
            out.append(("not divisible",j)); continue
        co=[int(x) for x in quo.all_coeffs()]
        out.append((int(quo.degree()) if not quo.is_zero else -1,min(co),sum(x<0 for x in co)))
    print("anchor",anchor,"Bernstein (degree,min,negative)",out,flush=True)
    if all(isinstance(t[0],int) and not t[2] for t in out):
        break
```
