```python
from math import comb, factorial, prod
from fractions import Fraction

# Test the whole parameter region, not only selected codimensions:
# Y=q^7 V, V=1+z, z>=0; q^w=q^5 V U, U=q^(2-c) in [0,1].
# Use degree-6 Bernstein coefficients in U and ordinary coefficients in z.
stable = [s for s in range(32) if not (s & (s << 1))]
masks = []
for m in range(64):
    ranks = [j+1 for j in range(6) if m >> j & 1]
    row = [0]*4
    for s in stable:
        t = 63 ^ s
        if (m & t) == m:
            row[s.bit_count()] += (-1)**(t.bit_count()-m.bit_count())
    masks.append((ranks,row))

def product_poly(q, i, j):
    p = [1]
    for h in range(i,j):
        a = q**h
        p = [x-a*y for x,y in zip([0]+p,p+[0])]
    return p

def coefficient_grid(q):
    den = {(i,j):prod(q**j-q**h for h in range(i,j))
           for j in range(1,7) for i in range(j)}
    D = den[0,6]
    rows = {}
    for ranks, row in masks:
        j,l = (ranks[0],ranks[-1]) if ranks else (0,0)
        divisor = prod(den[i,k] for i,k in zip([0]+ranks,ranks))
        scale, rem = divmod(D,divisor)
        assert not rem
        g = rows.setdefault((j,l),[0]*4)
        for k in range(4):
            g[k] += scale*row[k]

    # D times each gamma coefficient, in the power basis V^a U^b.
    power = [[[0]*7 for _ in range(7)] for _ in range(4)]
    for (j,l), row in rows.items():
        if j == 0:
            for k in range(4):
                power[k][0][0] += row[k]
            continue
        p, e = product_poly(q,0,j), product_poly(q,j,l)
        for i in range(1,j+1):
            for t, et in enumerate(e):
                v = p[i]*et*q**(7*t)
                for k,r in enumerate(row):
                    power[k][i+t][0] += r*v*q**(7*i)
                    power[k][i+t][i] -= r*v*q**(5*i)

    scale = factorial(6)
    bern = [[scale*comb(h,b)//comb(6,b) if b<=h else 0
             for b in range(7)] for h in range(7)]
    grid = []
    for h in range(7):
        for d in range(7):
            grid.append(tuple(
                (1-q)**k * sum(power[k][a][b]*comb(a,d)*bern[h][b]
                               for a in range(d,7) for b in range(h+1))
                for k in range(4)))
    if q == 2:
        assert grid[6*7] == tuple(scale*D*(1-q)**k*g for k,g in
                                  enumerate([1230390,11263886,16500016,2190246]))
    return grid

# D/divisor is a polynomial: writing F_j=prod_{i=1}^j(q^i-1),
# it is q^(15-binomial(l,2)) * (F_6/F_l) * the Gaussian multinomial
# for the successive rank gaps summing to l. Its degree is <=36.
# Each remaining flag numerator has degree <=42 in q, and (1-q)^k
# costs <=3, so all grid polynomials have degree <=81.
bases = [2,3,4,5,8,12]
grids = [coefficient_grid(q) for q in range(2,max(bases)+83)]
probes = list(map(Fraction,
    "0 1/4 1/3 2/5 3/7 1/2 4/7 3/5 2/3 3/4 1 3/2 2 3 4 6 8 12 16".split()))
coeffs = {t:tuple(t.numerator**k*t.denominator**(3-k) for k in range(4))
          for t in probes}

def valid(grid,t,sg,strict):
    A,B,C,D = coeffs[t]
    for idx,(a,b,c,d) in enumerate(grid):
        value = sg*(A*a+B*b+C*c+D*d)
        if value < 0 or (strict and idx%7==0 and value==0):
            return False
    return True

def candidates(grid):
    return {(t,sg) for t in probes for sg in (-1,1) if valid(grid,t,sg,True)}

finite = {q:candidates(grids[q-2]) for q in range(2,max(bases))}
tail = {q:candidates(grids[q-2]) for q in bases}
diff = grids
for order in range(1,83):
    diff = [[tuple(y-x for x,y in zip(u,v)) for u,v in zip(left,right)]
            for left,right in zip(diff,diff[1:])]
    for q in bases:
        a = diff[q-2]
        if order == 82:
            assert not any(any(row) for row in a)
        tail[q] = {(t,sg) for t,sg in tail[q] if valid(a,t,sg,False)}

# Newton's formula: nonnegative forward differences at Q certify every
# integer q>=Q. Ordered signs +,-,+,- certify three distinct negative roots.
def witness(found):
    for u in map(Fraction,["1/2","3/7","2/5","4/7","1/3","3/5","2/3","1/4","3/4"]):
        for v in map(Fraction,["2","3/2","1","3","4"]):
            for w in map(Fraction,["12","8","16","6"]):
                if u<v<w and all(p in found for p in
                                 [(Fraction(0),1),(u,-1),(v,1),(w,-1)]):
                    return tuple(map(str,(u,v,w)))
    return None

for label,sets in [("single q",finite),("all integer q >=",tail)]:
    for q,found in sets.items():
        cert = witness(found)
        print(label,q,"ordered probes t for Gamma(-(q-1)t):",cert,
              "" if cert else sorted((str(t),sg) for t,sg in found))
```
