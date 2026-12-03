```python
from fractions import Fraction as F
from itertools import product
from math import prod
from shutil import which
import subprocess

if which("gap"):
    gap = r'''
if LoadPackage("ctbllib") <> fail then
  g := CharacterTable("F4(2)");;
  if g <> fail then
    for names in [["S8(2)", "Sp8(2)"],
                  ["O8+(2).3.2", "O8+(2).S3", "O8+(2):S3"]] do
      h := fail;
      for n in names do
        h := CharacterTable(n);
        if h <> fail then break; fi;
      od;
      if h <> fail then
        f := GetFusionMap(h,g);
        if f = fail then
          maps := PossibleClassFusions(h,g);
          source := "possible";
        else
          maps := [f];
          source := "stored";
        fi;
        z := SizesCentralizers(g);
        o := OrdersClassRepresentatives(g);
        results := [];
        for m in maps do
          missing := Difference([1..Length(z)],Set(m));
          primeTo3 := Filtered(missing,i->o[i] mod 3 <> 0);
          AddSet(results,[Sum(primeTo3,i->1/z[i]),Sum(missing,i->1/z[i])]);
        od;
        Print(Identifier(h)," -> ",Identifier(g)," ",source,
              " maps: ",Length(maps)," [3'-subtotal, total]: ",results,"\n");
        if Length(maps)=1 then
          Print("missing [order,centralizer]: ",List(missing,i->[o[i],z[i]]),"\n");
        fi;
      fi;
    od;
  fi;
fi;
QUIT;
'''
    try:
        r = subprocess.run(["gap", "-q", "-b", "-T"], input=gap,
                           capture_output=True, text=True, timeout=90)
        print(r.stdout, r.stderr, flush=True)
    except subprocess.TimeoutExpired as e:
        print("GAP timed out:", e.stdout, flush=True)
else:
    print("GAP unavailable; computing a fusion-independent certificate.")

import numpy as np
from sympy import Matrix

# Store 2w for each Weyl matrix w, so half-integral entries stay exact.
I = np.eye(4, dtype=np.int64)
simple = [(0,1,-1,0), (0,0,1,-1), (0,0,0,1), (1,-1,-1,-1)]
gens = []
for r in map(np.array, simple):
    num = 4*np.outer(r,r)
    assert np.all(num % (r@r) == 0)
    gens.append(2*I - num//(r@r))
W = [2*I]
seen = {W[0].tobytes()}
for w in W:
    for s in gens:
        a = w@s
        assert np.all(a % 2 == 0)
        a = a//2
        if a.tobytes() not in seen:
            W.append(a)
            seen.add(a.tobytes())
W = np.stack(W)
assert len(W) == 1152

# All 48 roots in doubled Euclidean coordinates.
roots = np.array([v for v in product(range(-2,3), repeat=4)
                  if sorted(map(abs,v)) in ([0,0,0,2],[0,0,2,2],[1,1,1,1])])
assert len(roots) == 48

# At odd primes, Euclidean coordinates identify torus p-torsion with F_p^4.
# A Weyl orbit gives a rational semisimple class iff it is stable under doubling.
records = {}
for p in (7,13,17):
    seen = np.zeros(p**4, dtype=bool)
    seen[0] = True
    place = np.array([p**i for i in range(4)])
    records[p] = []
    for k in range(1,p**4):
        if seen[k]:
            continue
        x = (k//place) % p
        orb = ((W@x)*pow(2,-1,p)) % p
        seen[orb@place] = True
        matches = np.flatnonzero(np.all(orb == (2*x)%p, axis=1))
        if not len(matches):
            continue
        van = roots[(roots@x)%p == 0]
        # Choose a Frobenius correction fixing the vanishing roots pointwise:
        # the derived centralizer is then split.
        j = next(j for j in matches if np.array_equal(van@W[j].T, 2*van))
        numerator = abs(int(Matrix(4*I-W[j]).det()))
        assert numerator % 16 == 0
        torus = numerator//16
        norms = tuple(sorted(set(map(int,(van*van).sum(axis=1)))))
        records[p].append((tuple(map(int,x)),len(van),norms,torus))
        assert np.count_nonzero(np.all(orb == x, axis=1)) == (6 if len(van) else 1)
    print("order",p,"[representative, #vanishing roots, squared lengths, torus order]:",
          records[p])

# Independently count the 2-elements and order-4 elements of the split A2(2)
# factors. Six equal-length vanishing roots give A2; its split torus at 2 is trivial.
eye = np.eye(3,dtype=np.int64)
orders = []
for v in product(range(2), repeat=9):
    a = np.array(v).reshape(3,3)
    if int(Matrix(a).det()) % 2:
        b = a.copy()
        o = 1
        while not np.array_equal(b,eye):
            b = (b@a)%2
            o += 1
        orders.append(o)
n2 = sum(o & (o-1) == 0 for o in orders)
n4 = orders.count(4)
print("A2(2): size, #2-elements including identity, #order 4:",len(orders),n2,n4)

assert len(records[7]) == 2
assert all(n==6 and len(lens)==1 and t==7 for _,n,lens,t in records[7])
assert all(n==0 and t==p for p in (13,17) for _,n,_,t in records[p])
H = 6 * 2**12 * (2**4-1) * prod(2**(2*i)-1 for i in (1,2,3))
G = 2**24 * prod(2**i-1 for i in (2,6,8,12))
assert H%13 and H%17 == 0+H%17 and H%17 != 0 and G%H == 0
print("|G|, |H|, degree:",G,H,G//H)

# Sp8(2) has only one order-7 class (dual irreducible 3-spaces plus
# a fixed plane), and its centralizer 7 x Sp2(2) has no order 4.
# Therefore one entire 7-class's 2-elements in its centralizer contribute;
# for the other 7-class count only the order-4 elements in its centralizer.
mass7 = F(n2+n4, 7*len(orders))
mass13, mass17 = [sum(F(1,t) for _,_,_,t in records[p]) for p in (13,17)]
subtotal = mass7+mass13+mass17
print("certified B4-missing 3'-order contributions: 7-part",mass7,"order 13",mass13)
print("additional H-missing order-17 mass:",mass17)
print("lower bound (no regular unipotents needed):",subtotal,
      "excess over 89/325:",subtotal-F(89,325))
```
