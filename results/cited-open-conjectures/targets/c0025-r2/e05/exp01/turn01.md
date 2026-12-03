```python
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
from importlib.util import find_spec
import shutil
import subprocess
import sys

print("GAP:", shutil.which("gap"), "Sage:", shutil.which("sage"),
      "libgap:", find_spec("libgap") is not None, flush=True)
for root in dict.fromkeys([Path.cwd(), Path(sys.prefix) / "share/gap/pkg",
                           Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")]):
    if root.is_dir():
        print("local marks resources:", [p.name for p in root.iterdir()
              if any(s in p.name.lower() for s in ("tomlib", "mark", "gap-tom"))])
if shutil.which("gap"):
    r = subprocess.run(["gap", "-q", "-b", "-T"],
                       input='Print(LoadPackage("tomlib"), "\\n");; '
                             'if IsBound(AllLibTomNames) then Print(AllLibTomNames(), "\\n"); fi; QUIT;\n',
                       text=True, capture_output=True, timeout=30)
    print(r.stdout, r.stderr, flush=True)

def product(a, b):
    return tuple(a[j] for j in b)

def projective_gens(p):
    # The elementary translation and inversion generate PSL(2,p).
    return (tuple((x+1) % p for x in range(p)) + (p,),
            (p,) + tuple((-pow(x, -1, p)) % p for x in range(1, p)) + (0,))

def cycle(n, *letters):
    perm = list(range(n))
    for a, b in zip(letters, letters[1:] + letters[:1]):
        perm[a] = b
    return tuple(perm)

def full_marks(name, gens, expected):
    identity = tuple(range(len(gens[0])))
    elts = [identity]
    index = {identity: 0}
    for a in elts:
        for b in gens:
            c = product(a, b)
            if c not in index:
                index[c] = len(elts)
                elts.append(c)
    n = len(elts)
    assert n == expected
    mul = [[index[product(a, b)] for b in elts] for a in elts]
    gs = [index[g] for g in gens]
    conj = [[mul[mul[s][x]][mul[s].index(0)] for x in range(n)] for s in gs]

    def generated(ss):
        seen, todo = {0}, [0]
        for x in todo:
            for s in ss:
                y = mul[s][x]
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        return frozenset(seen)

    reps, generators, orbits, owner = [], [], [], {}
    def register(H, ss):
        if H in owner:
            return
        i = len(reps)
        reps.append(H)
        generators.append(ss)
        orbit = [H]
        owner[H] = i
        for K in orbit:
            for c in conj:
                L = frozenset(c[x] for x in K)
                if L not in owner:
                    owner[L] = i
                    orbit.append(L)
                else:
                    assert owner[L] == i
        orbits.append(orbit)

    register(frozenset([0]), ())
    for H, ss in zip(reps, generators):
        # <H,x> is unchanged throughout HxH. Extending by every
        # double coset, from every discovered class, exhausts subgroups.
        remaining = set(range(n)) - H
        while remaining:
            x = min(remaining)
            right_coset = [mul[x][h] for h in H]
            remaining.difference_update(mul[h][y] for h in H for y in right_coset)
            register(generated(ss + (x,)), ss + (x,))

    diag = []
    for H, orbit in zip(reps, orbits):
        q, r = divmod(n, len(H)*len(orbit))
        assert not r
        diag.append(q)
    M = [[diag[i]*sum(K <= L for L in orbit) for K in reps]
         for i, orbit in enumerate(orbits)]
    full = next(i for i, H in enumerate(reps) if len(H) == n)
    assert sum(len(O) == 1 for O in orbits) == 2

    actual = Counter(owner[generated((g,))] for g in range(n))
    weights = {}
    for c in actual:
        d = len(reps[c])
        phi = sum(gcd(k, d) == 1 for k in range(1, d+1))
        assert M[c][c] == diag[c]
        weights[c], r = divmod(phi*n, d*M[c][c])
        assert r == 0 and weights[c] == actual[c]
    assert sum(weights.values()) == n
    assert all(sum(row[c]*w for c, w in weights.items()) == n for row in M)

    maxima = [h for h in range(len(reps)) if h != full and
              not any(M[k][h] for k in range(len(reps)) if k not in (h, full))]
    results = []
    for h in maxima:
        missed = [(c, len(reps[c]), diag[c], w) for c, w in weights.items() if not M[h][c]]
        D = sum(t[-1] for t in missed)
        results.append((n//len(reps[h]), D, Fraction(D, n), 325*D-89*n))
        if 325*D <= 89*n:
            print("HIT:", name, h, "H generators", [elts[g] for g in generators[h]],
                  "missed (class,order,diagonal,weight)", missed)
    print(name, "order", n, "table rows", len(M), "cyclic columns", len(weights),
          "unrestricted sum", sum(weights.values()),
          "maximal actions (index,D,delta,gap)", sorted(results), flush=True)

for p in (5, 7, 11, 13):
    full_marks(f"PSL(2,{p})", projective_gens(p), p*(p*p-1)//2)
full_marks("A6", (cycle(6, 0, 1, 2), cycle(6, 1, 2, 3, 4, 5)), 360)
```
