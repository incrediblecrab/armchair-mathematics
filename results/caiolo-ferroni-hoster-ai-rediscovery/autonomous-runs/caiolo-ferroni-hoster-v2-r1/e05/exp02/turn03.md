```python
import sympy as s
from functools import cache
from math import prod

q, p, k, u, v = s.symbols("q p k u v")
L = q-1

@cache
def gb(n,j):
    if not 0 <= j <= n:
        return 0
    if not j:
        return 1
    return s.expand(gb(n-1,j-1) + q**j*gb(n-1,j))

masks = range(16)
ranks = {i: [j+1 for j in range(4) if (i>>j)&1] for i in masks}
f = {i: s.expand(prod(gb(5-a,b-a) for a,b in zip([0]+ranks[i],ranks[i])))
     for i in masks}
def h(i,t):
    return (-1)**((i^t).bit_count()) if i&t == t else 0
w = {t: s.expand(L*sum(h(i,t) for i in (11,13,14))-2*h(15,t)-L**2*h(10,t))
     for t in masks}
print("weights for D=(q-1)B-2A-(q-1)^2 C:", list(w.values()))

# Baseline f[T] is multiplied by p, 1-delta_2, or 1 according
# as the smallest rank is 1, 2, or >=3. delta_j is the PG fraction
# of rank-j spaces not spanned in the restriction.
# For flags above a retained point the deficit beyond this baseline
# is <= sum(delta_j/q) over the other specified ranks.
# Without a point, the deficit beyond baseline is <= sum(delta_j)
# over specified j>=3, including the smallest if it is >=3.
baseline = s.expand(sum(w[t]*f[t]*(p if t&1 else 1) for t in masks))
loss = {2: s.expand(sum(w[t]*f[t] for t in masks if t&3 == 2)),
        3: 0, 4: 0}
for t in masks:
    if w[t] == 0:
        continue
    sig = s.Poly(w[t],q).shift(4).all_coeffs()
    assert all(c>=0 for c in sig) or all(c<=0 for c in sig)
    if all(c<=0 for c in sig):
        continue
    for j in ranks[t]:
        if j==1 or (j==2 and not t&1):
            continue
        loss[j] += w[t]*f[t]/(q if t&1 else 1)
print("D baseline p=0:", s.factor(baseline.subs(p,0)))
print("D baseline slope:", s.factor(s.diff(baseline,p)))
for j in (2,3,4):
    loss[j] = s.factor(loss[j])
    num, den = s.fraction(loss[j])
    print("loss", j, "numerator, denominator positive for q>=4:",
          min(s.Poly(num,q).shift(4).all_coeffs()),
          min(s.Poly(den,q).shift(4).all_coeffs()))
    print("   ", loss[j])

# Cantelli gives delta_j <= k/[(k-1)^2 q^(j-2)], k=pq.
# Certify the resulting lower bound for every q>=k>=K by the exact
# expansion q=K+u+v, k=K+u. No floating point or grid interpolation.
lower = s.factor(baseline.subs(p,k/q)
                 - k/(k-1)**2 * sum(loss[j]/q**(j-2) for j in (2,3,4)))
num, den = s.fraction(lower)
print("clearing denominator:", den)
poly = s.Poly(num,q,k)
for K in (4,5,6,7,8,10,12,16,24,32):
    z = s.Poly.from_dict({}, (u,v))
    a,b = (s.Poly(expr,u,v) for expr in (K+u+v, K+u))
    z = sum((c*a**i*b**j for (i,j),c in poly.terms()), z)
    vals = z.coeffs()
    print("K", K, "monomials",len(vals),"minimum",min(vals),"constant",z.TC(),
          "negative terms",sum(c<0 for c in map(int,vals)))
    if min(vals)>0:
        break

# First-order expansion of the normalized ratio, treating delta_2=ell/q.
# Normalize A,B,C by full-flag count F, F/(q+1), F/(q+1)^2 respectively.
ell, t = s.symbols("ell t")
forms = []
for inds, power in (((15,),0),((11,13,14),1),((10,),2)):
    val=sum(sum(h(i,z) for i in inds)*f[z]*
            (p if z&1 else (1-ell/q if z&3==2 else 1)) for z in masks)
    num,den=s.fraction(s.cancel(val*(q+1)**power/f[15]))
    n,d=s.Poly(num,q),s.Poly(den,q)
    assert n.degree()==d.degree()
    lead=n.LC()/d.LC()
    corr=s.factor((n.nth(n.degree()-1)-lead*d.nth(d.degree()-1))/d.LC())
    forms.append((lead,corr))
print("normalized (leading, 1/q terms) A,B,C:",forms)
(a,aa),(b,bb),(c,cc)=forms
r=b**2/(a*c)
r1=s.factor(r*(2*bb/b-aa/a-cc/c))
print("ratio correction",s.collect(s.expand(r1),ell),
      "at half density",r1.subs(p,s.Rational(1,2)))
```
