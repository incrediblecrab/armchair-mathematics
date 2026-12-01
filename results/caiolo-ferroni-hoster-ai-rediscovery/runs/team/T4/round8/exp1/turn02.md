```python
from math import comb, factorial
import sympy as S

n, k, u = S.symbols("n k u")
C = [
    (4372570663690567016601562500, 5679167106987228231562500000, 647205191846900655731437500, 8224846026690211444890000),
    (182190909235477447509765625, 1368081180675397465526156250, 737405082296964037276575000, 17096992584066300796171850),
    (291991237401885986328125, 5209080429201928484701875, 8215862764506728815936775, 771947034765856198736173),
    (18718441244628906250, 641639094662616317500, 1824190345734360210000, 351789280976402031956),
    (49829726968750, 2837849440077025, 11445708734042850, 3034570508607178),
    (10172525, 579833956, 2339680937, 620524086),
    (1, 57, 230, 61),
]
loss = (1, 114, 720, 272)
def falling(x, j):
    return S.prod(x-i for i in range(j))

def disc3(d,c,b,a):
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# Work with F=720^4 D, an integral quartic in k with the same roots.
p = [S.Poly(sum(C[j][i]*(720//factorial(j))*falling(n,j) for j in range(7))
            - 720*k*loss[i], k,n, domain=S.ZZ) for i in range(4)]
F = disc3(*p)
def N(x):
    return S.Poly(x,n,domain=S.ZZ)
cs = [S.Poly.from_dict({(j,):v for (i,j),v in F.terms() if i==h}, n, domain=S.ZZ)
      for h in range(5)]
e,d,c,b,a = cs
I = 12*a*e - 3*b*d + c*c
J = 72*a*c*e + 9*b*c*d - 27*a*d*d - 27*b*b*e - 2*c**3
R = (a*(4*I**3-J**2)).exquo_ground(27)
def fiber(m):
    return S.Poly.from_list([f.eval(m) for f in reversed(cs)],k)
for m in (9,14,1000):
    f = fiber(m)
    assert f.resultant(f.diff()) == R.eval(m)
print("degrees in n of F's ascending k-coefficients:",[h.degree() for h in cs])
print("resultant degree:",R.degree())
critical = []
for f, mult in R.primitive()[1].sqf_list()[1]:
    ri = f.intervals(inf=9,eps=S.Rational(1,128))
    print("square-free component: degree, multiplicity, isolators on n>=9:",f.degree(),mult,ri)
    critical.extend(ab for ab,_ in ri)

# The two upper boundaries are K=(falling(n-1,6)+720*delta)/(7*720).
# Evaluate after clearing the positive denominator.
den = 5040
print("lower boundary, n>=9: sign at 9, root isolators:",S.sign(e.eval(9)),e.intervals(inf=9))
for delta in (0,6):
    num = N(falling(n-1,6)+720*delta)
    end = sum((cs[i]*num**i*den**(4-i) for i in range(5)),N(0))
    print("upper boundary delta",delta,"sign at 9, root isolators:",S.sign(end.eval(9)),end.intervals(inf=9))

# Take adjacent integers around each exceptional fiber, and one integer
# in each residue branch of each intervening cell if present.
samples = {9,14}
cuts = {9}
for l,h in critical:
    for m in range(max(9,int(S.floor(l))-1),int(S.ceiling(h))+2):
        cuts.add(m)
        samples.add(m)
starts = sorted(cuts)
for l,h in zip(starts, starts[1:]+[starts[-1]+15]):
    for div in (False,True):
        m = next((i for i in range(l+1,min(l+8,h)) if (i%7==0)==div),None)
        if m is not None:
            samples.add(m)
for m in sorted(samples):
    K = (comb(m-1,6) + 6*(m%7==0))//7
    f = fiber(m)
    fu = S.Poly.from_list([f.nth(i)*K**i for i in range(4,-1,-1)],u).primitive()[1]
    ri = fu.intervals(eps=S.Rational(1,16))
    print("n =",m,"isolators for k/K(n):",ri,"roots on [0,1]:",fu.count_roots(0,1))
```
