```python
from itertools import combinations
import sympy as sp

# Uniform near-equality test for KG(9,2), allowing all 36 cells to vary.
# Fix matching 01,23,45,67. Point 8 is unmatched. A good cell is an
# anchor (matched edge) or a spoke to 8. All other cells are bad.
# Group 0 may have an arbitrarily large split among its three good cells.
E = list(combinations(range(9), 2))
blocks = [set((2*i, 2*i+1)) for i in range(4)]
anchor = [E.index(tuple(sorted(b))) for b in blocks]
spokes = [[E.index((v,8)) for v in sorted(b)] for b in blocks]
groups = [[anchor[i]] + spokes[i] for i in range(4)]
good = sum(groups, [])
bad = sorted(set(range(36)) - set(good))
H = sp.Matrix([[int(bool(set(e) & set(f))) for f in E] for e in E])
L = sp.zeros(36,4)
for i,G in enumerate(groups):
    for j in G:
        L[j,i] = 1
for x in bad:
    for i,b in enumerate(blocks):
        if b.intersection(E[x]):
            L[x,i] = sp.Rational(1,2) if i == 0 else 1
R = H - L*L.T

# On the good cells R is complete multipartite on the spokes, zero on
# anchors. After weighting it has at most one positive eigenvalue
# (rank-one minus PSD), and trace zero. Its negative energy is therefore
# at most half its squared Frobenius norm. Add its weighted positive part
# to the good block of the Gram trial; mixed and bad entries do not change.
V = sp.zeros(12,4)
for i in range(4):
    for j in spokes[i]:
        V[good.index(j),i] = 1
assert R.extract(good,good) == V*(sp.ones(4)-sp.eye(4))*V.T
# With c_i the good group masses, S_i their spoke masses, and g=sum c_i:
# D_good = sum (c_i-g/4)^2 + 2 sum_{i<j} S_i S_j.
# The resulting good squared error is at most D_good/2.

# Verify sharp linear bounds for every bad row, on the full cone where
# anchor 0 is at least as heavy as either of its two spokes.
rays = []
for p,q in [(0,0),(0,1),(1,0),(1,1)]:
    w = sp.zeros(36,1)
    for j,v in zip(groups[0],(1,p,q)):
        w[j] = v
    rays.append(w)
for j in good:
    if j not in groups[0]:
        w = sp.zeros(36,1)
        w[j] = 1
        rays.append(w)

for x in bad:
    touch = [i for i,b in enumerate(blocks) if b.intersection(E[x])]
    assert len(touch) == 2
    for w in rays:
        c = [sum(w[j] for j in G) for G in groups]
        s = sum(w[j] for S in spokes[1:] for j in S)
        hx = (H.row(x)*w)[0]
        ex = sum(R[x,j]**2*w[j] for j in good)
        assert hx >= sum(c[i]/(2 if i==0 else 1) for i in touch) - s
        assert ex <= (c[0]/4 if 0 in touch else 0) + s
assert max(abs(r) for r in R.extract(bad,bad)) <= 2

# The bad cells omit point 8. Verify h_bad >= b^2/4, where b is their
# total mass, by a PSD term plus an entrywise nonnegative term.
U = sp.Matrix([[int(i in E[j]) for i in range(8)] for j in bad])
N = U*U.T/2-sp.eye(len(bad))
assert min(N) >= 0
assert (H.extract(bad,bad)-sp.ones(len(bad))/4
        == U*(8*sp.eye(8)-sp.ones(8))*U.T/16 + N)

# Let eta bound b/g, sum_{i!=0} S_i/g, and every |c_i/g-1/4|.
# Each mixed density contribution hx/g is at least 3/8-5eta/2;
# each mixed squared error ex/g is at most 1/16+5eta/4.
# The bad-bad squared error <= 4b² costs at most 2eta per 2bg.
e = sp.symbols("eta", nonnegative=True)
quarter = sp.Rational(1,4)
h1 = sp.expand(3*(quarter-e)/2-e)
h2 = sp.expand(2*(quarter-e)-e)
assert sp.factor(h2-h1) == (1-4*e)/8
den = h1-quarter
num = sp.expand((quarter+e)/4 + e + 2*e)
ratio = sp.factor(num/den)
cut = sp.solve(3*den/4-num,e)[0]
assert den.subs(e,cut)>0 and sp.factor(sp.diff(ratio,e)).is_positive
print("D >= D_good + 2bg*(",den,")")
print("s^- <= D_good/2 + 2bg*(",num,")")
print("s^-/D <=",ratio,"for 0 <= eta < ",sp.solve(den,e)[0])
print("3/4 bound certified throughout eta <=",cut)
print("limiting upper bound as eta -> 0:",ratio.subs(e,0))

# Check that the neighborhood covers EVERY equality support, not just
# a pure matching. At D=0 the occupied support is a simplex-face minimum.
# Its Hessian is PSD on sum-zero vectors. For H_ij=1, e_i-e_j is null
# there, so the two H rows coincide on the support (their difference is
# constant and its i-entry is zero). Thus H consists of all-ones blocks.
# Their masses have squared sum 1/4, forcing four equal blocks since a
# matching has size <=4. Distinct blocks use disjoint ground points.
sizes = [p for p in __import__("itertools").combinations_with_replacement(range(2,10),4)
         if sum(p)<=9]
assert sizes == [(2,2,2,2),(2,2,2,3)]
print("ground-point block sizes at D=0:",sizes)
print("Choose a largest edge in the possible triple as anchor 0, and the"
      " other three pair edges as anchors. Then eta=0. For a sequence"
      " approaching that support, rechoose the largest triple edge if tied."
      " Compactness therefore gives limsup s^-/D <= 1/2 as D/n² -> 0;"
      " the full-support family from turn 2 attains this limit.")
```
