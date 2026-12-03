```python
from collections import defaultdict
from fractions import Fraction
from math import gcd, prod
import shutil
import subprocess

G = 2**36 * prod([2**12-1, 2**9+1, 2**8-1, 2**6-1, 2**5+1, 2**2-1]) // 3
H = 2**17 * 3**9 * 5**2 * 7 * 11 * 13
assert G % H == 0
print("|G|, |H|, degree:", G, H, G//H, flush=True)

if shutil.which("gap"):
    program = r'''
if LoadPackage("ctbllib") <> fail then
  g := CharacterTable("2E6(2)");; h := CharacterTable("Fi22");;
  if g <> fail and h <> fail then
    og := OrdersClassRepresentatives(g);; oh := Set(OrdersClassRepresentatives(h));;
    sz := SizesConjugacyClasses(g);; names := ClassNames(g);;
    Print("tables: ", Identifier(g), " ", Identifier(h), "\n");
    Print("H orders: ", oh, "\n");
    cert := function(label, miss)
      local d;
      d := Sum(sz{miss});
      Print(label, " (class, size): ", List(miss, i->[names[i],sz[i]]), "\n");
      Print("D or lower bound: ", d, " proportion: ", d/Size(g),
            " margin: ", 325*d-89*Size(g), "\n");
    end;;
    absent := Filtered([1..Length(sz)], i->not og[i] in oh);;
    cert("orders absent", absent);
    f := GetFusionMap(h,g);;
    if f <> fail then
      cert("stored fusion complement", Difference([1..Length(sz)],Set(f)));
    elif 325*Sum(sz{absent}) < 89*Size(g) then
      fs := PossibleClassFusions(h,g);;
      Print("compatible fusion count: ",Length(fs),"\n");
      misses := Set(List(fs,x->Difference([1..Length(sz)],Set(x))));;
      for miss in misses do cert("compatible complement",miss); od;
    fi;
    Print("TABLES_DONE\n");
  fi;
fi;
QUIT;
'''
    try:
        p = subprocess.run(["gap", "-q", "-b", "-r", "-T"], input=program,
                           text=True, capture_output=True, timeout=180)
        print(p.stdout, p.stderr, flush=True)
        tables_done = p.returncode == 0 and "TABLES_DONE" in p.stdout
    except subprocess.TimeoutExpired as e:
        print("GAP timed out:", e.stdout, flush=True)
        tables_done = False
else:
    print("No GAP executable; computing the ambient odd-part distribution from rational tori.")
    tables_done = False

if not tables_done:
    import numpy as np
    from sympy import Matrix, ZZ, divisors
    from sympy.matrices.normalforms import smith_normal_form

    C = 2*np.eye(6, dtype=np.int8)
    for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
        C[i,j] = C[j,i] = -1
    I = np.eye(6, dtype=np.int8)
    S = []
    for i in range(6):
        s = I.copy()
        s[i] -= C[i]
        S.append(s)
    def mat(key):
        return np.frombuffer(key, dtype=np.int8).reshape(6,6)
    queue = [I.tobytes()]
    W = set(queue)
    for key in queue:
        w = mat(key)
        for s in S:
            k = (w @ s).tobytes()
            if k not in W:
                W.add(k)
                queue.append(k)
    assert len(W) == 51840
    Ci = Matrix(C.tolist()).inv()
    torus_weights = defaultdict(int)
    for rep in queue:
        if rep not in W:
            continue
        W.remove(rep)
        cl = [rep]
        for key in cl:
            w = mat(key)
            for s in S:
                k = (s @ w @ s).tobytes()
                if k in W:
                    W.remove(k)
                    cl.append(k)
        # On the coroot lattice the twisted Frobenius coset is -2W.
        # Quotient the simply connected torus by its rational center of order 3.
        A = Matrix((I + 2*mat(rep)).tolist())
        M = A*Ci
        assert all(x.is_Integer for x in M) and abs(A.det()) == 3*abs(M.det())
        snf = smith_normal_form(M, domain=ZZ)
        factors = tuple(abs(int(snf[i,i])) for i in range(6) if abs(snf[i,i]) != 1)
        torus_weights[factors] += len(cl)
    assert sum(torus_weights.values()) == 51840
    mass = defaultdict(Fraction)
    for factors, weight in sorted(torus_weights.items()):
        exact = {}
        for d in divisors(max(factors, default=1)):
            exact[d] = prod(gcd(d,a) for a in factors) - sum(v for k,v in exact.items() if d%k == 0)
            mass[d] += Fraction(weight * exact[d], 51840 * prod(factors))
        assert sum(exact.values()) == prod(factors)
        if any(d%17 == 0 or d%19 == 0 or d%33 == 0 for d,v in exact.items() if v):
            print("torus invariant factors, Weyl weight, order counts:", factors, Fraction(weight,51840), exact)
    assert sum(mass.values()) == 1 and all((v*G).denominator == 1 for v in mass.values())
    print("odd part of ambient element order -> exact proportion:")
    print(" ".join(f"{d}:{v}" for d,v in sorted(mass.items()) if v))
    for mods in [(17,19), (17,19,33)]:
        v = sum(v for d,v in mass.items() if any(d%m == 0 for m in mods))
        D = int(v*G)
        print("order divisible by at least one of", mods, "mass", v, "count", D,
              "margin", 325*D-89*G)
```
