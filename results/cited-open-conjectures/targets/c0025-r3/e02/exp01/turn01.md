```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd, prod
import shutil
import subprocess
import numpy as np
from sympy import Matrix

Gorder = 2**24 * prod(2**i - 1 for i in (2, 6, 8, 12))
Horder = 2**16 * prod(2**i - 1 for i in (2, 4, 6, 8))
assert Gorder == 69888 * Horder
print("G order, H order, degree:", Gorder, Horder, Gorder // Horder)

def table_test():
    gap = shutil.which("gap")
    if not gap:
        print("No GAP executable on PATH.")
        return False
    script = r'''
if LoadPackage("ctbllib") = fail then QUIT_GAP(1); fi;
g := CharacterTable("F4(2)");; h := CharacterTable("S8(2)");;
if g = fail or h = fail then QUIT_GAP(1); fi;
f := GetFusionMap(h,g);;
if f = fail then
  fs := PossibleClassFusions(h,g);;
  Print("Possible fusion count: ",Length(fs),"\n");
else
  fs := [f];; Print("Stored class fusion\n");
fi;
cg := SizesCentralizers(g);; ch := SizesCentralizers(h);;
nm := ClassNames(g);; ord := OrdersClassRepresentatives(g);;
masses := [];; seen := [];;
for f in fs do
  pi := List(cg,x->0);;
  for j in [1..Length(f)] do
    pi[f[j]] := pi[f[j]] + cg[f[j]]/ch[j];
  od;
  if pi[1] <> 69888 or not ForAll(pi,IsInt)
     or Sum([1..Length(pi)],i->pi[i]/cg[i]) <> 1 then
    Error("invalid induced character");
  fi;
  z := Positions(pi,0);;
  if not ForAll(Filtered([1..Length(pi)],i->ord[i] mod 13=0),i->i in z)
     then Error("13 check failed"); fi;
  d := Sum(z,i->1/cg[i]);; AddSet(masses,d);
  if not z in seen then
    Add(seen,z);
    Print("degree=",pi[1]," zero classes and centralizers=",
          List(z,i->[nm[i],cg[i]]),"\ndelta=",d," margin=",d-89/325,"\n");
  fi;
od;
Print("distinct masses: ",masses,"\n");
if Length(masses)=1 then Print("DECIDED\n"); fi;
QUIT_GAP(0);
'''
    try:
        p = subprocess.run([gap, "-q", "-b", "-T"], input=script, text=True,
                           capture_output=True, timeout=100)
    except subprocess.TimeoutExpired:
        print("GAP table computation timed out.")
        return False
    print(p.stdout, p.stderr[-1200:])
    return p.returncode == 0 and "DECIDED" in p.stdout

if not table_test():
    # Independent exact lower bound: group elements whose odd part already
    # misses H. Enumerate the rational maximal tori in both root systems.
    I = np.eye(4, dtype=int)
    gen = []
    for i in range(3):
        a = I.copy()
        a[[i, i+1]] = a[[i+1, i]]
        gen.append(2*a)
    a = I.copy()
    a[0, 0] = -1
    gen.extend([2*a, 2*I - np.ones((4, 4), dtype=int)])

    def key(a):
        return tuple(map(int, a.ravel()))

    def weyl_classes(gens):
        ident = 2*I
        group = {key(ident): ident}
        stack = [ident]
        while stack:
            a = stack.pop()
            for s in gens:
                b = (s @ a)//2
                k = key(b)
                if k not in group:
                    group[k] = b
                    stack.append(b)
        left = set(group)
        out = []
        while left:
            k = min(left)
            a = group[k]
            left.remove(k)
            stack = [a]
            size = 0
            while stack:
                b = stack.pop()
                size += 1
                for s in gens:
                    c = (s @ b @ s)//4
                    t = key(c)
                    if t in left:
                        left.remove(t)
                        stack.append(c)
            out.append((a, size))
        return len(group), out

    # Odd torsion is unchanged by the power-of-two lattice indices between
    # the standard coordinate lattice and the B4/F4 cocharacter lattices.
    cache = {}
    def ambient_class(d, x):
        common = gcd(d, *x)
        d, x = d//common, tuple(i//common for i in x)
        if (d, x) not in cache:
            orb = {x}
            stack = [x]
            half = (d+1)//2
            while stack:
                v = stack.pop()
                h = (sum(v)*half) % d
                images = [tuple((i-h) % d for i in v),
                          ((-v[0]) % d, *v[1:])]
                for i in range(3):
                    images.append(v[:i] + (v[i+1], v[i]) + v[i+2:])
                for t in images:
                    if t not in orb:
                        orb.add(t)
                        stack.append(t)
            c = (d, min(orb))
            for t in orb:
                cache[d, t] = c
        return cache[d, x]

    def semisimple_masses(gens, expected):
        n, classes = weyl_classes(gens)
        assert n == expected
        mass = defaultdict(Q)
        for w, count in classes:
            m = Matrix(w-I)  # w stores twice the Weyl matrix.
            d = abs(int(m.det()))
            assert d % 2 == 1
            adj = m.adjugate()
            cols = [tuple(int(adj[i,j]) % d for i in range(4)) for j in range(4)]
            pts = {(0,)*4}
            stack = list(pts)
            while stack:
                v = stack.pop()
                for col in cols:
                    t = tuple((x+y) % d for x,y in zip(v,col))
                    if t not in pts:
                        pts.add(t)
                        stack.append(t)
            assert len(pts) == d
            for c, mult in Counter(ambient_class(d,v) for v in pts).items():
                mass[c] += Q(count*mult, n*d)
        assert sum(mass.values()) == 1
        return mass

    gm = semisimple_masses(gen, 1152)
    hm = semisimple_masses(gen[:-1], 384)
    assert len(gm) == 16 and hm.keys() <= gm.keys()
    print("Odd-part classes: (order, F4 Weyl orbit representative),",
          "G mass, H mass (aggregated in ambient classes)")
    for c in sorted(gm):
        print(c, gm[c], hm.get(c,0))
    missing = sum(v for c,v in gm.items() if c not in hm)
    # Within each odd-part class, at most its H mass can be covered in G:
    # add the sizes of its intersections with all 69,888 point stabilizers.
    lb = sum(max(Q(0),v-hm.get(c,0)) for c,v in gm.items())
    print("Wholly missing odd-part mass:", missing)
    print("Lower bound using stabilizer union:", lb, "margin:", lb-Q(89,325))
```
