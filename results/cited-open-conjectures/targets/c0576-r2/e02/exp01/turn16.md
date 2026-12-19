```python
from itertools import combinations
from collections import Counter
import sympy as sp

# An arbitrary-matroid subcase where a failed virtual load is harmless:
# all exterior lines of positive weight have weight 2 and pass through q
# outside T, and every marked plane passes through q. Contract q rather
# than adjoining virtual intersections for unrelated exterior lines.
#
# M/q restricts to M|T. Its atoms are the lines K through q. Subtract
# their heights to normalize its nef restriction (the [q,E] interval).
# Its degree becomes h+2-2s. At the contraction line spanned by q and
# central i its weight is at least c_i+2*delta_i-2*m_i, with equality
# if marked. These target weights are nonnegative by [q,H]; when
# unmarked they are c_i. Lower all other contraction weights to zero.
# Lowering nonnegative line weights preserves all rank-three flag tests.
# Call the resulting nef class B. The other nef class A=(h;c_i) comes
# from M|T by intersection. On this ONE surface lattice R=(A+B)/2.

h,s,c,m,delta,N,es,es2,es3,k,v,j=sp.symbols('h s c m delta N es es2 es3 k v j')
a=h+2
# Expand V before reducing to a surface square. N other planes over i,
# es_j the j-th power sum of the increments. Charge the noncentral
# plane cubes to i. No assumption on how many such planes there are.
inner=-(N*c**3+3*c*c*es+3*c*es2+es3)-3*(a-(h+N*c+es))*c*c-2*N*c**3
assert sp.expand(inner+6*c*c+3*c*es2+es3)==0
# For a selected exterior line, its k planes have weights 2+c_i
# when visible, 2 otherwise. The k-j nonvisible plane cubes are
# charged exactly once (a plane containing two selected lines has b>=4).
outer=-3*(a-(2*k+v))*4-2*(k-1)*8-8*(k-j)
assert sp.expand(outer-(-12*h-8+12*v+8*j))==0

u=sp.symbols('u')  # delta-m
ambient=sp.expand(a**3-h**3+(-12*h-8)*s-6*(h+1-s)**2)
local=sp.expand(-6*c*c-12*c*u-8*u+6*(c+u)**2)
assert sp.expand(local-(6*(u*u-u)-2*u))==0
assert sp.expand(ambient+6*s*(s-1)-2*(1-s))==0
print("exact radial cubic bound: V <= 6 R^2 + 2*(1-s-sum_i u_i), u_i=delta_i-m_i")
print("dropped nonnegative quantities: unmarked sums 3*c_i*sum(e^2)+sum(e^3), and uncharged exterior plane cubes")

# Every two selected lines are in their common plane through q, whose
# intersection with T must be a line (weight >=4). Thus sum m(m-1)=s(s-1).
# This verifies the Q transformation and the cubic bound independently on
# all possible abstract collections of intersection blocks for s<=6,
# without restricting the number of central lines or using symmetry.
def block_systems(n):
    edges=set(combinations(range(n),2))
    blocks=[(b,set(combinations(b,2))) for z in range(2,n+1) for b in combinations(range(n),z)]
    def rec(rem,ms):
        if not rem:
            yield ms
            return
        p=min(rem)
        for b,ee in blocks:
            if p in ee and ee<=rem: yield from rec(rem-ee,ms+[len(b)])
    yield from rec(edges,[])
C2=lambda n:n*(n-1)//2
for n in range(7):
    count=0
    for ms in block_systems(n):
        us=[1-x for x in ms]+[1,0,1]  # arbitrary additional unforced marks
        assert sum(C2(x) for x in us)==C2(n)
        assert 6*sum(x*x for x in us)-8*sum(us)+ambient.subs(s,n)==2*(1-n-sum(us))
        count+=1
    print("s",n,"exact abstract pair partitions",count)

# R nef and integral. If R^2>0 the paper's rank-three theorem applies.
# If R^2=0, A and B are forward causal in diag(1,-1,...,-1); h>0,
# so A is isotropic and B proportional to A (also if B=0). Consequently
# u_i=(1-s)c_i/h and sum u_i^2=(1-s)^2. The pair identity then forces
# sum u_i=1-s, so the exact cubic bound gives V<=0, not a counterexample.
assert sp.expand((1-s)**2-s*(s-1))==1-s
print("isotropic branch: sum u_i=(1-s)^2-s(s-1)=1-s, hence V<=0")

# Check this certificate on the nonmodular 12-point family, including
# its missing virtual intersection. Two distinct rank-three carriers
# suffice: A extends from T; B lives in M/q with q=6.
E=frozenset(range(12)); T=frozenset(range(6)); q=6
I=[frozenset((0,1)),frozenset((2,3)),frozenset((4,5))]
special=[T]+[i|{10,11} for i in I]+[i|{q}|set(x) for i,x in zip(I,combinations((7,8,9),2))]
planes=special+[frozenset(x) for x in combinations(E,3) if not any(set(x)<=J for J in special)]
conlines=[J-{q} for J in planes if q in J]
t=sp.symbols('t',integer=True,nonnegative=True); x=t+2
hh=3*x; dd=hh+1
rr={J:(x+1 if any(i<=J for i in I) else 0) for J in conlines}
# The average empty witness need not be integral; verify it symbolically
# for all t. In A put x on ONE endpoint of each central pair. In B put
# t there and 2 at each of 7,8,9. Each marked line gets exactly t+4.
w={p:sp.Integer(0) for p in E-{q}}
for i in I: w[min(i)]=(x+t)/2
for p in (7,8,9): w[p]+=1
assert sp.expand(sum(w.values())-dd)==0
def nonnegative(poly):
    return all(v>=0 for v in sp.Poly(sp.expand(poly),t).all_coeffs())
assert all(nonnegative(sum(w[p] for p in J)-v) for J,v in rr.items())
assert all(nonnegative(dd-sum(v for J,v in rr.items() if p in J)) for p in w)
sq=sp.factor(dd**2-sum(v*v for v in rr.values()))
chi=sp.factor(((dd-1)*(dd-2)-sum(v*(v-1) for v in rr.values()))/2)
print("nonmodular family: reduced empty witness",[(p,v) for p,v in w.items() if v],
      "R^2",sq,"Q",chi,"virtual excess at unrelated line 10,11",sp.expand(3*(x+1)-dd))
```
