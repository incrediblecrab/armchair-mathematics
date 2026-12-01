```python
import sympy as s
from math import gcd

q, t = s.symbols("q t")
def poly(row):
    return s.Poly.from_list(row[::-1], q, domain=s.ZZ)

p0 = 30*s.prod(s.Poly(q**i-1, q) for i in range(1,5))
P = {
    2: [p0] + list(map(poly, [
        [195,-393,-195,426,198,588,-654,-426,-393,-195,942],
        [-593,590,923,789,-1339,-2855,-2723,-255,2706,2799,2624],
        [-52,618,-182,-1442,-2714,-2224,820,2728,4314,2892,648]])),
    3: [p0] + list(map(poly, [
        [203,-405,-203,434,202,608,-666,-434,-405,-203,958],
        [-607,596,947,827,-1383,-2937,-2866,-330,2712,2838,2696],
        [-60,648,-190,-1514,-2880,-2420,716,2712,4394,2970,672]]))}
D = {
    2: [p0-poly([0]*6+[13])] + list(map(poly, [
        [195,-393,-269,217,-85,379,-945,-426,-393,-195,942],
        [-593,216,-65,-823,-3191,-4093,-3407,-255,2706,2799,2624],
        [-88,138,-1142,-2582,-3854,-2884,676,2728,4314,2892,648]])),
    3: [p0-poly([0]*6+[12])] + list(map(poly, [
        [203,-405,-271,242,-58,416,-930,-434,-405,-203,958],
        [-607,253,47,-636,-3060,-4057,-3484,-330,2712,2838,2696],
        [-93,214,-1058,-2547,-3913,-3019,584,2712,4394,2970,672]]))}
binary = {
    ('P',2):(9450,691797,4503695,3524632), ('D',2):(8618,653149,4293125,3378160),
    ('P',3):(9450,699941,4577245,3591436), ('D',3):(8682,664933,4387391,3459835)}
for j in (2,3):
    print("P-D rows ascending q",j,[(a-b).all_coeffs()[::-1] for a,b in zip(P[j],D[j])])
    print("binary D minus generic evaluation",j,[b-a.eval(2) for b,a in zip(binary['D',j],D[j])])

# Check the three rational cuts in x, not just individual real-rootedness.
# If q stays >=3 and the binary signs agree, these cuts isolate every
# zero below -1 uniformly, and reciprocity supplies the cuts above -1.
for x in [s.Rational(-11),s.Rational(-3),s.Rational(-3,2)]:
    z = x/(1+x)**2
    a,b = map(int,s.fraction(z))
    weight = [a**i*b**(3-i) for i in range(4)]
    sign = 1 if x == -3 else -1
    shifted,at2 = [],[]
    for name,fam in [('P',P),('D',D)]:
        for j,g in fam.items():
            val = sign*sum(c*h for c,h in zip(weight,g))
            shifted.append(min(val.shift(3).all_coeffs()))
            at2.append(sign*sum(c*h for c,h in zip(weight,binary[name,j])))
    print("x, t, sign, min signed coefficient after shift, min signed binary value:",
          x,z,sign,min(shifted),min(at2))
```
