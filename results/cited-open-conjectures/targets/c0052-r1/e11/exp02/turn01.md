```python
from math import comb
from fractions import Fraction
from collections import Counter
import sympy as sp

# F_h = sum x^a y^b z^c, with a=ee, b=oe, c the remaining nodes.
# Store grade k=(b+c)/2 and index j=b/2. Grades never decrease.
H = 512
F = {(0, 0): 1}
gam, mass = [], []
for h in range(H + 1):
    row = [F.get((4, j), 0) for j in range(5)]
    assert row == row[::-1]
    g0, g1, g2 = row[0], row[1]-4*row[0], row[2]-2*row[1]+2*row[0]
    gam.append((g0, g1, g2))
    mass.append(sum(row))
    if h == 4:
        print("h=4 row, gamma, discriminant:", row, gam[-1], g1*g1-4*g0*g2)
    if h == H:
        break
    nxt = Counter()
    for (k, j), v in F.items():
        a, b, c = 2*h+1-2*k, 2*j, 2*(k-j)
        # One site receives a chain or two siblings, or two sites each receive a leaf.
        terms = [(k,j,b+c+b*c), (k,j-1,comb(b,2)), (k,j+1,comb(c,2)),
                 (k+1,j,a+b+a*b), (k+1,j+1,a+c+a*c), (k+2,j+1,comb(a,2))]
        for K, J, w in terms:
            if w and K <= 4:
                nxt[K,J] += w*v
    F = nxt

# Independent direct tree enumeration, using parent indices. The two identical
# new labels are indexed by parent order at distinct sites, and in plane order
# as siblings; there is only one possible indexing for a chain.
trees = [(-1,)]
for h in range(4):
    new = []
    for p in trees:
        n = len(p)
        for i in range(n):
            new.extend((p+(i,i), p+(i,n)))
            new.extend(p+(i,j) for j in range(i+1,n))
    trees = new
row = [0]*5
for p in trees:
    level, deg = [0]*len(p), [0]*len(p)
    for j in range(1,len(p)):
        level[j] = level[p[j]]+1
        deg[p[j]] += 1
    ee, oe = [sum(d%2 == 0 and l%2 == s for d,l in zip(deg,level)) for s in (0,1)]
    if ee//2 == 0:
        row[oe//2] += 1
assert (row[0],row[1]-4*row[0],row[2]-2*row[1]+2*row[0]) == gam[4]
print("direct enumeration: total trees, selected row:", len(trees), row)

# Mass generating functions using the Euler derivative for the old time h.
z = sp.symbols("z")
G = [sp.Integer(1)]
def theta(f):
    return sp.cancel(z*sp.diff(f,z))
for D in range(1,5):
    k = D-1
    f = G[k]
    af = sp.cancel(2*theta(f)+(1-2*k)*f)
    drive = 2*((k+1)*af+k*f)
    if D >= 2:
        k = D-2
        f = G[k]
        af = sp.cancel(2*theta(f)+(1-2*k)*f)
        drive += (2*theta(af)-2*k*af)/2
    drive = sp.cancel(drive)
    lam = comb(2*D+1,2)
    G.append(sp.cancel(z*drive/(1-lam*z)))
    print("D, dominant mass coefficient:", D, sp.cancel(z*drive).subs(z,sp.Rational(1,lam)))
print("G4 denominator:", sp.factor(sp.denom(G[4])))

# A finite certificate can establish the sign even for untested h.
# In mode (y+z)^(2k-r)(y-z)^r, the same-grade eigenvalue is
# ((2k-2r)^2+2k)/2. Symmetry in y,z permits only even r.
# Multiply each grade-k mode by h^m, 0<=m<=4-k. This is a closed
# constant-matrix recurrence: grade jumps s have h-degree at most s.
# On its grade-k diagonal block the time shift has Jordan size <=5-k.
# Thus the product below, followed by E-36, annihilates each grade-4 sequence.
poles = []
for k in range(5):
    ev = {((2*k-2*r)**2+2*k)//2 for r in range(0,2*k+1,2)}
    for b in ev:
        poles += [b]*(5-k)
poles.remove(36)
poles.sort()
print("factors before E-36:", sorted(Counter(poles).items()))
def diffs(seq):
    layers = [seq]
    for b in poles:
        x = layers[-1]
        layers.append([v-b*u for u,v in zip(x,x[1:])])
    x = layers[-1]
    assert all(v == 36*u for u,v in zip(x,x[1:]))
    return layers

# L=-16*Gamma(-1/4). Positive g0,g2,L give two distinct negative
# gamma roots by signs at -infinity,-1/4,0, hence four negative row roots.
seqs = [[v[i] for v in gam] for i in (0,2)]
seqs.append([4*b-16*a-c for a,b,c in gam])
layers = [diffs(s) for s in seqs]
B = next(h for h in range(4,H-len(poles)) if
         all(layer[h]>0 for table in layers for layer in table))
print("first simultaneous positive-difference certificate B:", B)
print("minimum over layers at B for g0,g2,L:",
      [min(layer[B] for layer in table) for table in layers])
print("finite prefix (h,gamma,discriminant):",
      [(h,gam[h],gam[h][1]**2-4*gam[h][0]*gam[h][2]) for h in range(4,B)])
print("dominant coefficients g0,g1,g2 via shift:",
      [Fraction(diffs([v[i] for v in gam])[-1][0],
                sp.prod(36-b for b in poles).__int__()) for i in range(3)])

R = [Fraction(b*b,4*a*c) for a,b,c in gam[4:]]
print("discriminants positive through",H,":",all(r>1 for r in R))
print("margin above/equal/below 9:",
      sum(r>9 for r in R),sum(r==9 for r in R),sum(r<9 for r in R))
print("successive margin increases/equalities/decreases:",
      sum(v>u for u,v in zip(R,R[1:])),sum(v==u for u,v in zip(R,R[1:])),
      sum(v<u for u,v in zip(R,R[1:])))
for h in (4,5,6,8,12,32,128,512):
    r = R[h-4]
    print("h, margin (exact or floor of 10^12 times margin):",h,
          str(r) if h<=8 else (10**12*r.numerator//r.denominator,"/10^12 rounded down"))
```
