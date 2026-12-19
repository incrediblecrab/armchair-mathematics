```python
from fractions import Fraction as Q
from math import gcd, prod
import shutil
import subprocess

gap = shutil.which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") <> fail then
  g := CharacterTable("2E6(2)");;
  h := CharacterTable("Fi22");;
  if g <> fail and h <> fail then
    og := OrdersClassRepresentatives(g);;
    oh := OrdersClassRepresentatives(h);;
    sz := SizesConjugacyClasses(g);;
    n := Size(g);;
    Print("tables: ", Identifier(g), " / ", Identifier(h), "\n");
    Print("Fi22 order-11 centralizers: ",
          SizesCentralizers(h){Positions(oh,11)}, "\n");
    Print("Fi22 has order 33: ", 33 in oh,
          "; parent order-33 centralizers: ",
          SizesCentralizers(g){Positions(og,33)}, "\n");
    absent := Difference(Set(og),Set(oh));;
    d := 0;;
    for k in absent do
      ix := Positions(og,k);;
      m := Sum(sz{ix});;
      d := d+m;;
      Print("order ",k," classes ",ClassNames(g){ix},
            " centralizers ",SizesCentralizers(g){ix},
            " elements ",m," mass ",m/n,"\n");
    od;
    Print("absent-order D_lower=",d," |G|=",n," mass=",d/n,
          " 325*D_lower-89*|G|=",325*d-89*n,"\n");
    if 325*d <= 89*n then
      f := GetFusionMap(h,g);;
      if f <> fail then maps := [f];
      else maps := PossibleClassFusions(h,g); fi;
      totals := [];;
      for f in maps do
        im := Set(f);;
        miss := Difference([1..Length(sz)],im);;
        AddSet(totals,Sum(sz{miss}));;
        Print("image ",im," complement ",miss," sizes ",sz{miss},"\n");
      od;
      Print("distinct fusion totals ",totals," signs ",
            List(totals,x->SignInt(325*x-89*n)),"\n");
    fi;
    Print("TABLE_SCREEN_COMPLETE\n");
  fi;
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b", "-T"], input=script, text=True,
                            capture_output=True, timeout=160)
    print(result.stdout, end="")
    if result.stderr:
        print(result.stderr)
    if "TABLE_SCREEN_COMPLETE" in result.stdout:
        raise SystemExit

# Independent order-33 test without character tables.
# ATLAS local data: the Fi22 action on 3-transpositions has stabilizer
# K=2.PSU6(2) and nontrivial subdegrees 693,2816.
q = 2
su6 = q**15 * prod(q**i - (-1)**i for i in range(2, 7))
K = 2 * su6 // 3
H = 3510 * K
assert H == 64561751654400
assert all(K % s == 0 and (K // s) % 11 != 0 for s in (693, 2816))
assert H % 17 and H % 19
# An 11-subgroup in K therefore fixes just the base point, so its
# Fi22-centralizer lies in K. Its GU6(2) primary dimensions are 5+1.
assert next(i for i in range(1, 11) if pow(4, i, 11) == 1) == 5
gu_c = (2**5 + 1) * (2 + 1)
# Determinant is onto via the 1-space. Quotient by Z(SU), then lift
# to 2.PSU: central factors coprime to 11 preserve the unique 11-lift.
h_c = 2 * (gu_c // 3 // 3)
print("Fi22: two-point stabilizer orders", [K//s for s in (693,2816)],
      "order-11 centralizer", h_c, "has order 33:", h_c % 3 == 0)
assert h_c == 22

# Count regular semisimple elements of the simple parent by rational
# maximal tori of the simply connected cover, testing order modulo Z.
import numpy as np
from sympy import Matrix
from collections import Counter, defaultdict

I = np.eye(6, dtype=np.int8)
A = 2*I
for i,j in [(0,2),(2,3),(3,4),(4,5),(1,3)]:
    A[i,j] = A[j,i] = -1
S = [I - I[:,i:i+1] @ A[i:i+1,:] for i in range(6)]
sigma = I[:,[5,1,4,3,2,0]]
W = [I]
seen = {I.tobytes()}
for w in W:
    for s in S:
        v = s @ w
        key = v.tobytes()
        if key not in seen:
            seen.add(key)
            W.append(v)
assert len(W) == 51840
roots = np.array(sorted({tuple(w[:,0]) for w in W}), dtype=np.int64)
assert len(roots) == 72
root_pairs = roots @ A
remaining = {(w @ sigma).tobytes() for w in W}
mass = defaultdict(Q)
rows = []
ntypes = 0
while remaining:
    rep = np.frombuffer(remaining.pop(), dtype=np.int8).reshape((6,6))
    orbit = [rep]
    for v in orbit:
        for s in S:
            u = s @ v @ s
            key = u.tobytes()
            if key in remaining:
                remaining.remove(key)
                orbit.append(u)
    cw = len(W)//len(orbit)
    M = Matrix(2*rep.astype(np.int64) - I)
    t = abs(int(M.det()))
    gens = np.array(t*M.inv(), dtype=np.int64).T
    points = [np.zeros(6, dtype=np.int64)]
    keys = {points[0].tobytes()}
    for v in points:
        for b in gens:
            u = (v+b) % t
            key = u.tobytes()
            if key not in keys:
                keys.add(key)
                points.append(u)
    assert len(points) == t
    cnt = Counter()
    for v in points:
        if np.all((root_pairs @ v) % t != 0):
            order_mod_center = t // gcd(t, *map(int, A @ v))
            cnt[order_mod_center] += 1
    for k,a in cnt.items():
        mass[k] += Q(a,t*cw)
        if k in (17,19,33):
            rows.append((k,t,cw,a,Q(a,t*cw)))
    ntypes += 1
assert ntypes == 25
N = (2**36 * prod((2**i + 1 if i in (5,9) else 2**i - 1)
                  for i in (2,5,6,8,9,12))) // 3
print("regular torus rows (simple order, cover torus size, Weyl centralizer,"
      " qualifying torus elements, mass):", sorted(rows))
print("all regular masses by simple order:",
      {k:str(mass[k]) for k in sorted(mass)})
lower = sum(mass[k] for k in (17,19,33))
D = lower*N
assert D.denominator == 1
print("|G|",N,"index",N//H,"D_lower",D,"delta_lower",lower,
      "excess over target",lower-Q(89,325),"325*D_lower-89*|G|",325*D-89*N)
```
