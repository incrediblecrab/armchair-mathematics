```python
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, prod

# Strengthen the limiting-margin test to an all-h test of R_h > R_{h+1} > 9.
H = 420
F = {(0, 0): 1}
gam = []
for h in range(H + 1):
    a0, a1, a2 = (F.get((4, j), 0) for j in range(3))
    gam.append((a0, a1-4*a0, a2-2*a1+2*a0))
    if h == H:
        break
    new = Counter()
    for (k, j), v in F.items():
        a, b, c = 2*h+1-2*k, 2*j, 2*(k-j)
        for K, J, w in ((k,j,b+c+b*c), (k,j-1,comb(b,2)), (k,j+1,comb(c,2)),
                        (k+1,j,a+b+a*b), (k+1,j+1,a+c+a*c), (k+2,j+1,comb(a,2))):
            if w and K <= 4:
                new[K,J] += w*v
    F = new

# After h=4 the zero mode has expired. Thus each gamma entry for h>=5
# is a sum of polynomials of degree <m times b^h. Products have bases
# b*c and degree <=m_b+m_c-2, taking the maximum at collisions.
single = {2:3, 3:4, 4:1, 5:2, 10:3, 12:1, 21:2, 36:1}
double = {}
for b,c in combinations_with_replacement(single,2):
    double[b*c] = max(double.get(b*c,0), single[b]+single[c]-1)
factors = sorted(b for b,m in double.items() for _ in range(m))
print("product annihilator order:", len(factors))

V = [a*c for a,b,c in gam]
D = [b*b-36*a*c for a,b,c in gam]
def growth(x, sign):
    return [sign*(v-1296*u) for u,v in zip(x,x[1:])]

# D>0 gives R>9. D_{h+1}<1296D_h and V_{h+1}>1296V_h then
# imply R_{h+1}<R_h, since R_h=9+D_h/(4V_h).
def certify(name, seq):
    layers = [seq[5:]]
    used = []
    for b in factors:
        x = layers[-1]
        y = [v-b*u for u,v in zip(x,x[1:])]
        if not any(y):
            # All remaining layers would be zero. The known annihilator
            # makes this exact: enough consecutive initial zeros suffice.
            assert len(y) >= len(factors)-len(used)-1
            last = b
            break
        used.append(b)
        layers.append(y)
    else:
        raise AssertionError("annihilator failed")
    B = next((h for h in range(5, min(150,5+len(layers[-1])))
              if all(layer[h-5]>0 for layer in layers)), None)
    print(name, "last nonzero layer has base", last, "number of shifts",len(used),
          "B",B,"minimum at B",None if B is None else min(x[B-5] for x in layers))
    print("nonpositive indices below B:", [] if B is None else
          [h for h in range(4,B) if seq[h]<=0], "value at h=4:",seq[4])
    if name == "D" and used.count(last) == 0:
        lead = Fraction(layers[-1][0],last**5*prod(last-b for b in used))
        print("D dominant coefficient:",lead)
        a = Fraction(644412713,2779166332800)
        print("leading coefficient of R-9 at (last/1296)^h:",lead/(64*a*a))
    return B

certify("D",D)
certify("1296 D_h - D_{h+1}",growth(D,-1))
certify("V_{h+1} - 1296 V_h",growth(V,1))
```
