```python
from fractions import Fraction
from itertools import product
import sympy as sp

# Put a full projective line V above an arbitrary spanning point set X in
# PG(2,q): keep V and ALL points over X under projection from V in PG(4,q).
# All three types of planes can then be averaged separately. Test whether
# this proves even the sharp full-PG lower bound for the requested ratio.
q = sp.symbols("q", positive=True)
Q = q*q+q+1
r0 = Q/q**2
c = (q+1)/q**4
pg = 1+c/r0
print("Full-PG quotient:",sp.factor(pg),flush=True)

# For the rank-three base write a=|mu|, u=sum_p |mu(p,X)|,
# l=sum_L (|L|-1), i=sum_L |L|. Set r=u/a and v=i/l.
# For d=dim(F intersect V) = 0,1,2 the TOTAL weights
# |mu(0,F)mu(F,1)| are T0,T1,T2. Their point ratios are
# r, v+1/q^2, r0 respectively.
a,u,l,i = sp.symbols("a u l i")
T0,T1,T2 = q**7*a,(q+1)*q**5*l,q**3*u
T = T0+T1+T2
J = sp.expand(q**7*u+(q+1)*q**5*(i+l/q**2)+T2*r0)
A,U = q**7*a,q**7*u+q**3*(q+1)*a

# Counting ingredients valid in EVERY spanning base X:
# (1) n a=sum_L(n-m)(m-1), (n-1)u=sum_L(n-m)m, m=|L|.
# With weights m-1, both n-m and m/(m-1) decrease with m.
# Chebyshev gives r >= n v/(n-1). Also v >= (q+1)/q,
# so n<=Q gives r>=r0 and r-v-1/q^2 >= (r-r0)/Q.
# (2) Fix p, then a=sum_{L not through p}(m-1). Distribute each
# summand equally over its m points: each other point gets at most
# q*q/(q+1), hence a<= (n-1)q^2/(q+1). Since l=a+n-1,
# l/a >= r0. Thus T1 and T2 are bounded below in terms of T0.
# To prove (r+c)T >= pg*J it now suffices that
# (r0+c)(T1/Q+T2) - c*T >= 0.
certificate = sp.expand((r0+c)*(T1/Q+T2)-c*T)
print("Sufficient counting certificate: coefficient of l, coefficient of u,",
      "and residual per a after l,u >= a*r0:")
terms = (sp.factor(certificate.diff(l)),sp.factor(certificate.diff(u)),
         sp.factor(certificate.subs({l:a*r0,u:a*r0})/a))
x = sp.symbols("x")
for v in terms:
    num,den = sp.fraction(sp.factor(v.subs(q,2+x)))
    assert min(sp.Poly(num,x).all_coeffs())>0 and min(sp.Poly(den,x).all_coeffs())>0
    print(sp.factor(v),flush=True)

# Independent rank-five check: count flags by actual inclusions of active
# subspaces, using type (d,F), F the projected flat of the base. Inside a
# given (d,F), multiplicity of (e,G) is [d choose e]_q q^((d-e)rank G)
# for G<=F. Recover W from signed strict-chain refinements. Avoid reusing
# any local Mobius-number formulas in this check.
from functools import cache
from itertools import combinations
@cache
def g(q,n,k):
    if not 0<=k<=n: return 0
    if k==0 or k==n: return 1
    return g(q,n-1,k-1)+q**k*g(q,n-1,k)

def enumerate_base(p):
    pts = [x for x in product(range(p),repeat=3) if next((v for v in x if v),0)==1]
    lines = [sum(1<<j for j,x in enumerate(pts) if sum(a*b for a,b in zip(x,h))%p==0)
             for h in pts]
    return pts,lines

def rankfive_check(p,X,lines):
    flats = [(0,0)]+[(X&(1<<j),1) for j in range(X.bit_length()) if X>>j&1]
    flats += [(X&h,2) for h in lines if (X&h).bit_count()>=2]+[(X,3)]
    types = [(d,m,k) for d in range(3) for m,k in flats]
    def down(t,b):
        e,G,k=t
        d,F,h=b
        return g(p,d,e)*p**((d-e)*k) if e<=d and G&F==G else 0
    @cache
    def chains(s,b):
        return 1 if not s else sum(down(t,b)*chains(s[:-1],t) for t in types
                                    if t[0]+t[2]==s[-1])
    top = (2,X,3)
    f = {s:chains(s,top) for k in range(5) for s in combinations(range(1,5),k)}
    return tuple(sum((-1)**len(s)*v for s,v in f.items() if set(R)<=set(s))
                 for R in [(),(1,),(3,),(1,3)])

for p in (2,3):
    pts,lines = enumerate_base(p)
    npts=len(pts)
    qp=p*p+p+1
    qratio=Fraction(p**4+p**3+p*p+p+1,p*p*qp)
    best,second,equal,total = None,None,0,0
    shapes = {}
    for X in range(1<<npts):
        if any(X&h==X for h in lines): continue
        n=X.bit_count()
        sizes=[(X&h).bit_count() for h in lines if (X&h).bit_count()>=2]
        ii=sum(sizes)
        ll=ii-len(sizes)
        aa=ll-n+1
        uu=ii-n
        assert n*aa==sum((n-m)*(m-1) for m in sizes)
        assert (n-1)*uu==sum((n-m)*m for m in sizes)
        assert (n-1)*uu*ll>=n*ii*aa and min(uu,ll)*p**2>=qp*aa
        w=(p**7*aa,p**7*uu+p**3*(p+1)*aa,
           p**7*aa+(p+1)*p**5*ll+p**3*uu,
           p**7*uu+(p+1)*p**5*ii+(p+1)*p**3*ll+p*qp*uu)
        shapes.setdefault(w,X)
        ratio=Fraction(w[1]*w[2],w[0]*w[3])
        assert ratio>=qratio
        total+=1
        equal+=(ratio==qratio)
        if best is None or ratio<best: best=ratio
        if ratio>qratio and (second is None or ratio<second): second=ratio
    for w,X in shapes.items():
        assert w==rankfive_check(p,X,lines)
    print("q, spanning bases, distinct rows independently checked, minimum,",
          "multiplicity, next ratio:",p,total,len(shapes),best,equal,second,flush=True)
```
