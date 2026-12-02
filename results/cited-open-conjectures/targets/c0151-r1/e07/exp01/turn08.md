```python
from itertools import combinations, combinations_with_replacement
import sympy as sp

Q = sp.Rational
E = list(combinations(range(9), 2))
U = sp.Matrix([[int(v in e) for v in range(9)] for e in E])
H = U*U.T - sp.eye(36)

# Normalize n=1. Write h=w^T H w, p=sum(w_e^2). Approximate H by
# alpha*UU^T + gamma*J. On disjoint, incident-distinct, and identical
# pairs the respective masses are 1-h, h-p, and p. Optimize the two
# Gram coefficients exactly, including their required nonnegativity.
h,p = sp.symbols("h p", real=True)
m0,m1,m2 = 1-h,h-p,p
err = 1/(1/m0+4/m1+1/m2)
gamma = err/m0
alpha = err*(2/m1+1/m2)
for residual, desired in zip(
    [-gamma, 1-gamma-alpha, 1-gamma-2*alpha],
    [-err/m0, 2*err/m1, -err/m2]
):
    assert sp.cancel(residual-desired) == 0
assert sp.cancel(m0*gamma**2+m1*(1-gamma-alpha)**2
                 +m2*(1-gamma-2*alpha)**2-err) == 0
# Zero masses follow by continuity. In particular p=h gives zero error.
print("global KG(9,2) PSD trial: s^-/n² <=", sp.factor(err))

# At fixed h, err peaks at p=h/3 and decreases thereafter.
# The nine ground-point loads have sum 2, giving h+p>=4/9.
assert sp.cancel(sp.diff(1/err,p) -
                 (3*p-h)*(p+h)/(p**2*(h-p)**2)) == 0
target = Q(3,4)*(h-Q(1,4))
for left,right,pworst in [
    (Q(1,4),Q(1,3),Q(4,9)-h),
    (Q(1,3),Q(7,16),h/3)
]:
    num,den = sp.cancel(target-err.subs(p,pworst)).as_numer_denom()
    if den.subs(h,left)<0:
        num,den = -num,-den
    f = sp.Poly(num,h)
    assert den.subs(h,left)>0 and sp.Poly(den,h).count_roots(left,right)==0
    roots = f.count_roots(left,right)
    print("h range", (left,right), "required polynomial >=0:", f.as_expr(),
          "root count:", roots)
    if left == Q(1,4):
        lo,hi = Q(7,25),Q(17,60)
        assert roots==1 and f.eval(lo)<0<f.eval(hi)
        for _ in range(24):
            mid=(lo+hi)/2
            if f.eval(mid)>0:
                hi=mid
            else:
                lo=mid
        print("unique cutoff h* in", (lo,hi),
              "; possible failure requires 2m/n² > 1-h* >", 1-hi)
    else:
        assert roots==0 and f.eval(left)>0

# Replay the near-equality proof from turn 7 with polynomial-identity
# checks, rather than structural comparisons of differently factored terms.
blocks = [{2*i,2*i+1} for i in range(4)]
anchor = [E.index(tuple(sorted(b))) for b in blocks]
spokes = [[E.index((v,8)) for v in sorted(b)] for b in blocks]
groups = [[anchor[i]]+spokes[i] for i in range(4)]
good = sum(groups,[])
bad = sorted(set(range(36))-set(good))
L = sp.zeros(36,4)
for i,G in enumerate(groups):
    for j in G:
        L[j,i] = 1
for x in bad:
    for i,b in enumerate(blocks):
        if b.intersection(E[x]):
            L[x,i] = Q(1,2) if i==0 else 1
R = H-L*L.T
V = sp.Matrix([[int(j in S) for S in spokes] for j in good])
assert R.extract(good,good) == V*(sp.ones(4)-sp.eye(4))*V.T
# Weighted good residual is rank-one minus PSD, with trace zero:
# its negative energy <= half its squared norm <= D_good/2.
rays = []
for r,s in [(0,0),(0,1),(1,0),(1,1)]:
    w = sp.zeros(36,1)
    for j,v in zip(groups[0],(1,r,s)):
        w[j] = v
    rays.append(w)
for j in good:
    if j not in groups[0]:
        w = sp.zeros(36,1)
        w[j] = 1
        rays.append(w)
for x in bad:
    touch = [i for i,b in enumerate(blocks) if b.intersection(E[x])]
    assert len(touch)==2
    for w in rays:
        c = [sum(w[j] for j in G) for G in groups]
        s = sum(w[j] for S in spokes[1:] for j in S)
        assert (H.row(x)*w)[0] >= sum(c[i]/(2 if i==0 else 1) for i in touch)-s
        assert sum(R[x,j]**2*w[j] for j in good) <= (c[0]/4 if 0 in touch else 0)+s
assert max(map(abs,R.extract(bad,bad)))<=2
U8 = U.extract(bad,range(8))
N = U8*U8.T/2-sp.eye(len(bad))
assert min(N)>=0
assert H.extract(bad,bad)-sp.ones(len(bad))/4 == U8*(8*sp.eye(8)-sp.ones(8))*U8.T/16+N

# g,b = good,bad mass. eta bounds b/g, nonzero-group spoke mass / g
# (groups 1,2,3 together), and max_i |c_i/g-1/4|.
e = sp.symbols("eta", nonnegative=True)
h1 = 3*(Q(1,4)-e)/2-e
h2 = 2*(Q(1,4)-e)-e
assert sp.expand(h2-h1-(1-4*e)/8)==0
den = h1-Q(1,4)
num = (Q(1,4)+e)/4+e+2*e
ratio = sp.factor(num/den)
cut = Q(1,164)
assert sp.expand(3*den/4-num-(1-164*e)/32)==0
assert den.subs(e,cut)>0 and sp.cancel(sp.diff(ratio,e)*(2-40*e)**2)==144
print("near equality: D >= D_good + 2bg*(",sp.expand(den),")")
print("s^- <= D_good/2 + 2bg*(",sp.expand(num),")")
print("for D>0 and eta<1/20, ratio <=",ratio,
      "; 3/4 certified for eta <=",cut,"; limiting bound",ratio.subs(e,0))

# At equality the form H is PSD on occupied sum-zero directions.
# For intersecting cells i,j, e_i-e_j is null there, so their rows agree
# on the support. Thus there are four disjoint equal-mass clique blocks
# of the intersection relation; each uses at least two ground points.
sizes = [s for s in combinations_with_replacement(range(2,10),4) if sum(s)<=9]
assert sizes==[(2,2,2,2),(2,2,2,3)]
print("equality block sizes:",sizes,
      "; choosing the largest edge of the possible triple as anchor 0",
      "covers every equality support. Hence limsup s^-/D <= 1/2",
      "as D/n² -> 0; turn 2 attains 1/2.")
```
