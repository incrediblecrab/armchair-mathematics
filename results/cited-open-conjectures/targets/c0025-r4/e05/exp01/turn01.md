```python
from pathlib import Path
from shutil import which
from subprocess import run
from itertools import permutations
from fractions import Fraction
from math import gcd

gap = which("gap")
print("GAP executable:", gap)
if gap:
    probe = r'''
if LoadPackage("tomlib") = true then
  Print("TomLib version: ", PackageInfo("tomlib")[1].Version, "\n");
  if IsBound(AllLibTomNames) then
    Print("Number of library names: ", Length(AllLibTomNames()), "\n");
  fi;
  Print("A5 table available: ", TableOfMarks("A5") <> fail, "\n");
else
  Print("TomLib unavailable to GAP\n");
fi;
QUIT;
'''
    p = run([gap, "-q", "-b"], input=probe, text=True,
            capture_output=True, timeout=40)
    print(p.stdout, p.stderr, "exit:", p.returncode)
for root in map(Path, [".", "/usr/share/gap/pkg", "/usr/local/share/gap/pkg",
                       "/opt/homebrew/share/gap/pkg", "/usr/share/gap",
                       "/usr/local/share/sagemath/local/share/gap/pkg"]):
    if root.is_dir():
        matches = sorted(p.name for p in root.iterdir()
                         if "tomlib" in p.name.lower() or p.name.lower() == "tom")
        if matches:
            print("Local table data:", root, matches)

# Reconstruct two complete tables' required marks independently of GAP.
def audit_alternating(n):
    G = [p for p in permutations(range(n))
         if sum(x > y for i, x in enumerate(p) for y in p[i+1:]) % 2 == 0]
    N = len(G)
    idx = {p: i for i, p in enumerate(G)}
    mul = [[idx[tuple(q[i] for i in p)] for q in G] for p in G]
    inv = [row.index(0) for row in mul]
    conj = [[mul[mul[z][h]][inv[z]] for h in range(N)] for z in range(N)]

    def generated(gs):
        seen, queue = {0}, [0]
        for a in queue:
            for g in gs:
                b = mul[a][g]
                if b not in seen:
                    seen.add(b)
                    queue.append(b)
        return frozenset(seen)

    reps, generators, orbits, owner = [], [], [], {}
    def register(H, gs):
        if H in owner:
            return
        orb = {frozenset(row[h] for h in H) for row in conj}
        i = len(reps)
        owner.update((K, i) for K in orb)
        reps.append(H)
        generators.append(gs)
        orbits.append(orb)

    register(frozenset({0}), ())
    # Extending one representative per conjugacy class suffices. For a fixed
    # H, all x in the same Hx give the same extension <H,x>.
    for i, H in enumerate(reps):
        covered = set(H)
        for x in range(N):
            if x not in covered:
                covered.update(mul[h][x] for h in H)
                gs = generators[i] + (x,)
                register(generated(gs), gs)

    cyclic = sorted({owner[generated((g,))] for g in range(N)})
    diag = [N // (len(H) * len(orb)) for H, orb in zip(reps, orbits)]
    phi = lambda k: sum(gcd(a, k) == 1 for a in range(1, k + 1))
    weight = {c: N * phi(len(reps[c])) // (len(reps[c]) * diag[c])
              for c in cyclic}
    assert sum(weight.values()) == N
    maxima = [i for i, H in enumerate(reps) if len(H) < N and not any(
        len(H) < len(K) < N and any(H <= L for L in orbits[j])
        for j, K in enumerate(reps))]
    print(f"A{n}: |G|={N}, subgroup classes={len(reps)}, "
          f"cyclic classes={len(cyclic)}, unrestricted sum={sum(weight.values())}")
    rows = []
    for i in maxima:
        marks = {c: diag[i] * sum(reps[c] <= K for K in orbits[i])
                 for c in cyclic}
        assert sum(weight[c] * marks[c] for c in cyclic) == N
        omitted = sorted((len(reps[c]), weight[c]) for c in cyclic if not marks[c])
        D = sum(w for _, w in omitted)
        assert D == N - len(set().union(*orbits[i]))
        rows.append((N // len(reps[i]), D, str(Fraction(D, N)),
                     325 * D - 89 * N, omitted))
    print("  (degree, D, delta, signed margin, omitted (cyclic order, mass))")
    for row in sorted(rows):
        print(" ", row)

for n in (5, 6):
    audit_alternating(n)
```
