```python
from collections import Counter
from math import comb, gcd
import sympy as sp

# Independent verification: start from boundary edges and Ptolemy, not
# from K, the half-polynomial formula, or any of the preceding search code.
a,b,c,z,d,e,f = sp.symbols("a b c z d e f")
p03, p14 = (a+c)/b, (b+c)/a
p35, p15 = (p03+z)/c, (1+z*p14)/c
p58, p69 = (d+f)/e, (e+f)/d
p08, p06 = (p58+z)/f, (1+z*p69)/f
p18 = (p58+p15*p08)/z
p36 = (p03+p35*p06)/z

N18,D18 = sp.fraction(sp.cancel(p18))
N36,D36 = sp.fraction(sp.cancel(p36))
assert D18 == a*c*e*f*z and D36 == b*c*d*f*z
den = D18**19*D36
vars6 = (a,b,c,d,e,f)
fixed = (-11,8,-9,4,-19,3)
target = tuple(v+int(den.as_powers_dict()[x]) for x,v in zip(vars6,fixed))
zshift = int(den.as_powers_dict()[z])
assert target == (8,9,11,5,0,23) and zshift == 20
print("numerator target (a,b,c,d,e,f), z denominator:",target,zshift)
print("N18 at e=0:",sp.factor(N18.subs(e,0)))
print("N36 at e=0:",N36.subs(e,0).expand())

# Direct sparse multiplication of the cleared Ptolemy numerators. All
# exponents are nonnegative, so discarding terms above target is exact.
vs = vars6 + (z,)
def terms(P):
    return [(ex,int(w)) for ex,w in sp.Poly(P,*vs).terms()]
arr = {(0,)*7:1}
for fac in [terms(N36)]+[terms(N18)]*19:
    nxt = Counter()
    for ex,w in arr.items():
        for ey,v in fac:
            t = tuple(i+j for i,j in zip(ex,ey))
            if all(t[i]<=target[i] for i in range(6)):
                nxt[t] += w*v
    arr = nxt
slice_z = {ex[6]-zshift:w for ex,w in sorted(arr.items()) if ex[:6]==target}
print("entire nonzero Laurent slice:",slice_z)
g = gcd(*slice_z.values())
print("common factor:",g,"normalized coefficients:",[v//g for v in slice_z.values()])
print("LC defect:",slice_z[-8]**2-slice_z[-9]*slice_z[-7])

# Short binomial certificate: extract d^5 f^23 after setting e=0,
# then a^8 b^9 c^11. The numerator z degrees must be shifted by -20.
short = (comb(19,8)*(comb(19,4)+z*comb(19,5))*(55*z**11+165*z**12)
         +comb(19,7)*comb(19,4)*(660*z**11+220*z**12))
assert sp.expand(short) == sum(v*z**(q+zshift) for q,v in slice_z.items())

def triangulation(edges):
    def crosses(x,y):
        a,b=x; c,d=y
        return a<c<b<d or c<a<d<b
    return (len(set(edges))==7 and all(1<j-i<9 for i,j in edges)
            and not any(crosses(x,y) for x in edges for y in edges))
initial = [(0,2),(2,4),(0,4),(0,5),(5,7),(7,9),(5,9)]
containing = [(1,3),(3,6),(6,8),(1,8),(1,6),(3,5),(0,8)]
assert triangulation(initial) and triangulation(containing)
print("containing triangulation:",containing,"monomial powers:",
      [19 if t==(1,8) else int(t==(3,6)) for t in containing])
```
