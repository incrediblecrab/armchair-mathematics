```python
from fractions import Fraction as F
from math import gcd
from sympy import divisors, mobius

G = 50_232_960
H = 2160
T = F(89, 325)

# Reconstruct the entire permutation character of the closest J3
# action, not just its zero mass. H=N(<3A>), H/<3A>=PGL2(9),
# C(3A)/<3A>=PSL2(9). For inner elements of order prime to 3
# the central C3 gives one lift of the same order and two of
# triple order. Each outer element inverts the kernel, so its
# three lifts have the same order as the element itself.
# Quotient counts: q(q+1)/2 split tori of order 8 and q(q-1)/2
# nonsplit tori of order 10; their intersections with PSL are
# the subgroups of squares. Each nonidentity semisimple element
# determines its eigenline pair, including for involutions.
from collections import Counter
inner, outer = Counter({1:1, 3:80}), Counter()
for n, ntori in [(8,45), (10,36)]:
    for j in range(1,n):
        (outer if j%2 else inner)[n//gcd(j,n)] += ntori
assert sum(inner.values()) == sum(outer.values()) == 360
hist = Counter()
for n,k in inner.items():
    if n==3:
        hist[3] += 3*k  # no order 9 in the centralizer
    else:
        hist[n] += k
        hist[3*n] += 2*k
for n,k in outer.items():
    hist[n] += 3*k
assert sum(hist.values())==H and hist[3]==242

# Resolve 3A vs 3B just by integrality and the actual line action.
# For b in 3B, C(b)=S has order 243. It contains a 3A by Sylow
# conjugacy. There are at most 18 elements of type 3A in S:
# each S has 8 central 3B's and is assigned 216 order-9 elements
# by x -> C(x^3), as in turn 18. Since b has odd order, any
# line it normalizes is centralized. Hence 1 <= fix(b) <= 9.
possible = []
for k in range(1,hist[3]+1):
    f = F(k*243,H)
    if f.denominator==1 and 1<=f<=9:
        possible.append(k)
assert possible == [80]
hist["3B"] = possible[0]
hist["3A"] = hist.pop(3)-hist["3B"]

m = {1:F(1,G),2:F(1,1920),"3A":F(1,1080),"3B":F(1,243),
     4:F(1,96),5:F(1,15),6:F(1,24),8:F(1,8),9:F(1,9),
     10:F(1,5),12:F(1,12),15:F(2,15),17:F(2,17),19:F(2,19)}
# Every hit order other than 3 has one conjugacy type of CYCLIC
# subgroup. Thus division by aggregate mass gives the individual
# character value even when an order splits into several classes.
pi = {k:F(hist[k],H)/v for k,v in m.items()}
assert all(v.denominator==1 for v in pi.values())
assert sum(m.values())==sum(m[k]*pi[k] for k in m)==1
rank=sum(m[k]*pi[k]**2 for k in m)
assert rank.denominator==1
print("J3/N(<3A>) classwise fixed counts:",
      " ".join(f"{k}:{int(v)}" for k,v in pi.items()))
print("degree",pi[1],"rank",rank)
# Test the restriction of the character to EVERY cyclic subgroup
# by recovering its full cycle decomposition via Mobius inversion.
for k,v in pi.items():
    n = 3 if isinstance(k,str) else k
    def fixed_power(e):
        order = n//gcd(n,e)
        if order!=3:
            return pi[order]
        return pi[k if n==3 else ("3B" if n==9 else "3A")]
    cycles={int(d):sum(int(mobius(d//e))*fixed_power(int(e))
                       for e in divisors(d))/int(d) for d in divisors(n)}
    assert all(x>=0 and x.denominator==1 for x in cycles.values())
    assert sum(d*x for d,x in cycles.items())==pi[1]
zero=[k for k in pi if pi[k]==0]
d=sum(G*m[k] for k in zero)
print("zero orders", zero, "counts by zero order", [int(G*m[k]) for k in zero],
      "D",d,"delta",d/G,"325D-89|G|",325*d-89*G)

# One further HN maximal stabilizer: H=(D10 x PSU3(5)).2.
# Its odd-order elements lie in the base. PSU3(5) has 5-exponent
# 5 (Jordan blocks have size <=3), and a 7-element lies in a
# regular Singer torus of order (25-5+1)/3=7. Thus no 25 or 21
# occurs in H. For 21 use C_HN(7)=7 x A5, and for 25 use the
# 3/50 lower bound from the extraspecial 5-local count in turn 11.
HN=2**14*3**6*5**6*7*11*19
u=5**3*(5**3+1)*(5**2-1)//3
h=20*u
assert HN%h==0 and gcd(h,11*19)==1
terms={19:F(2,19),"11-singular":F(1,11),21:F(1,21),25:F(3,50)}
s=sum(terms.values())
D=HN*s
assert D.denominator==1 and s>T
print("HN/(D10 x U3(5)).2 index",HN//h,
      "disjoint missed masses",{k:str(v) for k,v in terms.items()},
      "delta >=",s,"D >=",D,"325Dmin-89|G|",325*D-89*HN)
```
