```python
from fractions import Fraction as F
from math import prod
from shutil import which
import subprocess

gsize = 2**36 * prod(2**d - (-1)**d for d in (2, 5, 6, 8, 9, 12)) // 3
hsize = 2**17 * 3**9 * 5**2 * 7 * 11 * 13
print("|G|, |H|, degree:", gsize, hsize, gsize // hsize, flush=True)

if which("gap"):
    program = r'''
if LoadPackage("ctbllib") <> fail then
  h := CharacterTable("Fi22");;
  g := CharacterTable("2E6(2)");;
  if h <> fail then
    oh := OrdersClassRepresentatives(h);;
    Print("Fi22 element orders: ",Set(oh),"\n");
    Print("Fi22 order-7 centralizers: ",
          SizesCentralizers(h){Positions(oh,7)},"\n");
  fi;
  if h <> fail and g <> fail then
    if Size(h) <> HSIZE or Size(g) <> GSIZE then Error("wrong tables"); fi;
    og := OrdersClassRepresentatives(g);;
    cs := SizesConjugacyClasses(g);;
    miss := Filtered([1..Length(cs)],i -> not og[i] in oh);;
    d0 := Sum(cs{miss});;
    Print("Missing order, number of classes, exact mass:\n");
    for o in Set(og{miss}) do
      ix := Positions(og,o);
      Print(o," ",Length(ix)," ",Sum(cs{ix})/Size(g),"\n");
    od;
    Print("ORDER SCREEN: D0=",d0," mass=",d0/Size(g),
          " margin=",325*d0-89*Size(g),"\n");
    if 325*d0 < 89*Size(g) then
      f := GetFusionMap(h,g);;
      if f = fail then
        fs := PossibleClassFusions(h,g);;
        Print("Possible fusion count: ",Length(fs),"\n");
      else
        fs := [f];;
        Print("Stored fusion\n");
      fi;
      for f in fs do
        ix := Difference([1..Length(cs)],Set(f));
        d := Sum(cs{ix});
        Print("D=",d," delta=",d/Size(g)," margin=",325*d-89*Size(g),
              " missed classes=",ClassNames(g){ix},"\n");
      od;
    fi;
    Print("TABLES_DONE\n");
  fi;
fi;
QUIT;
'''.replace("GSIZE", str(gsize)).replace("HSIZE", str(hsize))
    try:
        p = subprocess.run([which("gap"), "-q", "-b"], input=program,
                           text=True, capture_output=True, timeout=170)
        print(p.stdout, p.stderr, flush=True)
        if "TABLES_DONE" in p.stdout:
            raise SystemExit
    except subprocess.TimeoutExpired as e:
        print("GAP timed out:", e.stdout, flush=True)

# Independent partial order screen if the ordinary tables are unavailable.
# Compute regular semisimple classes using E6 rational maximal tori.
import numpy as np
from sympy import Matrix, totient
from collections import defaultdict

I = np.eye(6, dtype=np.int16)
C = 2*I
for i, j in ((0,2), (2,3), (3,4), (4,5), (1,3)):
    C[i,j] = C[j,i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= C[i]
    S.append(s)

def orbit(seed, step):
    todo = [seed]
    seen = {seed.tobytes()}
    while todo:
        a = todo.pop()
        for s in S:
            b = step(a,s)
            k = b.tobytes()
            if k not in seen:
                seen.add(k)
                todo.append(b)
    return seen

W = orbit(I, lambda a,s: a@s)
roots = orbit(C[0], lambda a,s: a@s)
assert len(W) == 51840 and len(roots) == 72
R = Matrix([np.frombuffer(k, dtype=I.dtype).tolist() for k in roots])
left = W.copy()
mass = defaultdict(F)
while left:
    w = np.frombuffer(next(iter(left)), dtype=I.dtype).reshape(6,6)
    cl = orbit(w, lambda a,s: s@a@s)
    left.difference_update(cl)
    # The diagram involution is -w0, so the twisted Weyl coset is -W.
    A = Matrix((I + 2*w).tolist())
    det = abs(int(A.det()))
    assert det % 3 == 0
    n = det // 3
    if n not in (17,19,35):
        continue
    # The simply connected torus has square-free order 3*n.
    # Its cubes form its subgroup of order n. Test that no root
    # vanishes on that subgroup, so its generators are regular.
    B = 3*R*A.adjugate()
    regular = all(any(int(x) % det for x in B.row(i)) for i in range(72))
    cw = len(W)//len(cl)
    print("torus quotient order, Weyl centralizer, regular:", n, cw, regular)
    if regular:
        mass[n] += F(int(totient(n)), n*cw)
print("Certified regular masses by order:", sorted(mass.items()))
print("Orders 17,19 alone:", mass[17]+mass[19])
print("If order 35 is absent in Fi22:", sum(mass.values()),
      "excess over target:", sum(mass.values())-F(89,325))
```
