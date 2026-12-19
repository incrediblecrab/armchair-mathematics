```python
import shutil
import subprocess
from importlib.util import find_spec

gap = shutil.which("gap")
print("GAP:", gap, "Python packages:",
      {p: find_spec(p) is not None for p in ("libgap", "sage", "mmgroup")})
if gap:
    script = r'''
if LoadPackage("ctbllib") <> fail then
  G := CharacterTable("Co1");;
  Print("Co1 maximal tables: ", Maxes(G), "\n");
  for name in Maxes(G) do
    H := CharacterTable(name);;
    if H <> fail and Size(G)/Size(H) in [98280,8386560,8292375] then
      fus := GetFusionMap(H,G);;
      if fus = fail then
        Print(name, ": no stored fusion\n");
      else
        z := Difference([1..NrConjugacyClasses(G)],Set(fus));;
        D := Sum(SizesConjugacyClasses(G){z});;
        Print(Identifier(H)," degree=",Size(G)/Size(H),
              " zeros=",ClassNames(G){z}," D=",D," delta=",D/Size(G),
              " margin=",325*D-89*Size(G),"\n");
      fi;
    fi;
  od;
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                            capture_output=True, timeout=100)
    print(result.stdout, result.stderr)

# Establish an independent Leech-lattice model for the no-table case.
import numpy as np
from itertools import combinations
from collections import Counter
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

n = 24
I = np.eye(n, dtype=np.int64)
poly = sum(1 << i for i in [0,1,5,6,7,9,11])
gen = [poly << i for i in range(12)]
gen = [w | ((w.bit_count() & 1) << 23) for w in gen]
C = [0]
for w in gen:
    C += [v ^ w for v in C]
Cset = set(C)
octads = [w for w in C if w.bit_count() == 8]
def bits(w):
    return [i for i in range(24) if w >> i & 1]
def row(w):
    return [(w >> i) & 1 for i in range(24)]
assert Counter(w.bit_count() for w in C) == {0:1,8:759,12:2576,16:759,24:1}

t = 15
sextet = [t] + [w ^ t for w in octads if w & t == t]
assert len(sextet) == 6 and sum(sextet) == (1 << 24)-1
X = -2 * I
for k, block in enumerate(sextet):
    inds = bits(block)
    X[np.ix_(inds,inds)] += 1
    if k == 0:
        X[inds] *= -1
X *= 4   # all Euclidean transformations below have denominator 8

v = np.ones(24, dtype=np.int64)
v[0] = -3
rows = [8*I[-1], *[4*(I[i]-I[-1]) for i in range(23)],
        *[2*np.array(row(w)) for w in gen], v]
B = hermite_normal_form(Matrix(np.array(rows)).T).T
assert abs(B.det()) == 8**12
J = B.inv()*8
assert all(x.q == 1 for x in J)
B, J = (np.array(m.tolist(), dtype=np.int64) for m in (B,J))

shift = list(range(1,23)) + [0,23]
inv = [23 if x==0 else (-pow(x,-1,23))%23 for x in range(23)] + [0]
gens = [X, 8*I[shift], 8*I[inv]]
gens += [8*np.diag(1-2*np.array(row(w))) for w in gen]
for A in gens:
    assert np.array_equal(A @ A.T, 64*I)
    assert not np.any((B @ A @ J) % 64)
print("Leech model verified: determinant of unscaled basis =", 8**12,
      "sextet =", [bits(w) for w in sextet])

from fractions import Fraction
G = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
orders = [42305421312000, 495766656000, 2**11 * 244823040]
print("|Co1| =", G, "degrees =", [G//h for h in orders])
# A 13-element has no nonzero fixed residue: ord_13(2)=12, and
# the Leech 24-dimensional rational representation has no invariant
# summand for the fixed-point-free order-13 class. Independently,
# none of the three subgroup orders is divisible by 13.
assert all(h % 13 for h in orders)
```
