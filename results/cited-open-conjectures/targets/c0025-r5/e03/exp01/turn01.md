```python
from fractions import Fraction as Q
from collections import defaultdict, deque
from functools import reduce
from itertools import chain
from math import gcd, lcm
import shutil
import subprocess
import numpy as np
from sympy import Matrix

gap = shutil.which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") <> fail then
  for name in ["3D4(2)", "G2(3)", "F4(2)", "2F4(2)'"] do
    t := CharacterTable(name);;
    if t <> fail then
      Print("PARENT ", name, " ", Size(t), "\n");
      maxes := Maxes(t);;
      if maxes = fail then
        Print("NO MAXIMAL LIST; fusion sources: ", NamesOfFusionSources(t), "\n");
      else
        Print("MAXES ", maxes, "\n");
        for m in Set(maxes) do
          h := CharacterTable(m);;
          if h <> fail then
            f := GetFusionMap(h,t);;
            if f <> fail and ForAll(f,IsInt) then
              miss := Difference([1..NrConjugacyClasses(t)],Set(f));;
              d := Sum(SizesConjugacyClasses(t){miss});;
              n := Size(t)/Size(h);;
              if name <> "2F4(2)'" or n = 2925 then
                Print("FUSION ",name," ",m," index=",n," delta=",d/Size(t),
                      " margin=",325*d-89*Size(t)," missing=",ClassNames(t){miss},"\n");
              fi;
            elif name <> "2F4(2)'" then
              Print("NEED MATCH ",name," ",m," ",OrdersClassRepresentatives(h),
                    " ",SizesCentralizers(h),"\n");
            fi;
          else Print("NO TABLE ",m,"\n");
          fi;
        od;
      fi;
      Print("CLASS DATA ",name," ",OrdersClassRepresentatives(t)," ",SizesCentralizers(t),"\n");
    fi;
  od;
fi;
QUIT;
'''
    proc = subprocess.run([gap, "-q", "-b", "-x", "10000"], input=script,
                          capture_output=True, text=True, timeout=100)
    print(proc.stdout, proc.stderr, flush=True)
else:
    print("No GAP executable; computing directly with rational tori.", flush=True)

def experiment(name, q, cartan, diagram):
    # Cocharacters in the simple-coroot basis, torus coordinates in (Q/Z)^r.
    r = len(cartan)
    I = np.eye(r, dtype=np.int64)
    S = []
    for i, row in enumerate(cartan):
        a = I.copy()
        a[i] -= row
        S.append(a)
    sigma = I[:, diagram]
    def subgroup(indices):
        todo = [I]
        result = {I.tobytes(): I}
        for a in todo:
            for i in indices:
                b = a @ S[i]
                k = b.tobytes()
                if k not in result:
                    result[k] = b
                    todo.append(b)
        return todo
    W = subgroup(range(r))
    all_twists = {(w @ sigma).tobytes(): w @ sigma for w in W}
    remaining = set(all_twists)
    types = []
    classof = {}
    while remaining:
        key = min(remaining)
        y = all_twists[key]
        todo = [y]
        remaining.remove(key)
        for a in todo:
            classof[a.tobytes()] = len(types)
            for s in S:
                b = s @ a @ s
                k = b.tobytes()
                if k in remaining:
                    remaining.remove(k)
                    todo.append(b)
        A = Matrix(q*y-I)
        det = abs(int(A.det()))
        gens = np.array((A.inv()*det).tolist(), dtype=np.int64).T
        types.append((len(todo), det, gens))
    N = lcm(*(det for _, det, _ in types))
    matrices = np.stack(W)
    orbitkey = {}
    def canonical(v):
        k = tuple(map(int, v))
        if k not in orbitkey:
            orb = set(map(tuple, (matrices @ v % N).tolist()))
            a = min(orb)
            orbitkey.update(dict.fromkeys(orb, a))
        return orbitkey[k]

    mass = defaultdict(Q)
    type_supports = []
    for size, det, gens in types:
        zero = (0,)*r
        seen = {zero}
        todo = [zero]
        for v in todo:
            for g in gens:
                w = tuple(map(int, (v+g) % det))
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        assert len(todo) == det
        supp = set()
        for v in todo:
            k = canonical(np.array(v, dtype=np.int64)*(N//det))
            supp.add(k)
            # Semisimple-part mass: average uniform torus mass over the Weyl coset.
            mass[k] += Q(size, len(W)*det)
        type_supports.append(supp)
    assert sum(mass.values()) == 1
    ordermass = defaultdict(Q)
    for k, m in mass.items():
        ordermass[N//reduce(gcd,k,N)] += m
    print(name, "semisimple orders and exact total masses:",
          " ".join(f"{o}:{m}" for o,m in sorted(ordermass.items())), flush=True)

    # A semisimple class meeting a rational Levi has a representative in a
    # rational maximal torus of that Levi. Its commuting unipotent part can
    # be conjugated into the parabolic inside the semisimple centralizer.
    nodes = set(range(r))
    while nodes:
        i = min(nodes)
        omitted = {i}
        j = diagram[i]
        while j != i:
            omitted.add(j)
            j = diagram[j]
        nodes -= omitted
        J = set(range(r))-omitted
        inside = {classof[(w @ sigma).tobytes()] for w in subgroup(J)}
        covered = set(chain.from_iterable(type_supports[t] for t in inside))
        missing = sorted((N//reduce(gcd,k,N), m) for k,m in mass.items() if k not in covered)
        delta = sum(m for _,m in missing)
        print(name, "parabolic omitted nodes", sorted(omitted), "delta", delta,
              "difference", delta-Q(89,325), "missing (semisimple order, mass)",
              [(o,str(m)) for o,m in missing], flush=True)

experiment("3D4(2)", 2, [[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]], [2,1,3,0])
experiment("G2(3)", 3, [[2,-1],[-3,2]], [0,1])
experiment("F4(2)", 2, [[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], [0,1,2,3])
```
