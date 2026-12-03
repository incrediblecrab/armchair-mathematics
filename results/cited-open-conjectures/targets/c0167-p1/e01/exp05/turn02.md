```python
from sympy.polys.rings import ring
from sympy import ZZ

# Independent nonnegative offsets, including equal hubs as a control.
P, A, B, T, U = ring("A,B,T,U", ZZ)
a, b, t, r = A+1, B+1, T+2, U+1
h, k, s = a+t, b+t, r+1
z, w = h+r, k+r

# H = sum over line-graph edges of 2/(d+e), hence H <= R.
# Each pair below contributes its numerator/denominator to 2H.
terms = [
    (a*(a-1), h-1), (4*a*t, h-1+z), (t*(t-1), z),
    (b*(b-1), k-1), (4*b*t, k-1+w), (t*(t-1), w),
    (t*r*(r-1), s), (4*t*r, z+s), (4*t*r, w+s), (4*t, z+w),
]
D, N = P.one, P.zero
for num, den in terms:
    N, D = N*den + num*D, D*den

for label, twice_bound in [("mean hub degree", h+k), ("connector degree", 2*(r+2))]:
    poly = N - twice_bound*D
    neg = [(m,int(c)) for m,c in poly.items() if c < 0]
    print(label, "monomials", len(poly), "negative", len(neg),
          "constant", poly.get((0,0,0,0),0), "least coefficient", min(poly.values()))
    if neg:
        print("first negative monomials:", sorted(neg)[:5])

# Spectral cutoff: after eliminating leaves at x=M+1, restrict the
# hub coordinates to u1+u2=0. Couplings to ALL t connectors then vanish.
# The resulting diagonal terms are f1+f2 and t copies of g.
S, x, aa, bb, tt, rr = ring("x,aa,bb,tt,rr", ZZ)
f1 = (x-aa-tt)*(x-1)-aa
f2 = (x-bb-tt)*(x-1)-bb
g = (x-rr-2)*(x-1)-rr
print("spectral identities:",
      f1+f2 == x*(2*(x-1)-(aa+bb+2*tt))+2*tt,
      g == x*((x-1)-(rr+2))+2)
```
