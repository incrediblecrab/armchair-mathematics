```python
from pathlib import Path
from shutil import which
from math import gcd, lcm, prod
from fractions import Fraction as Q
from collections import Counter
import sys
import subprocess
import numpy as np
from sympy import Matrix

# Check installed-package records and public software directories for an
# offline CTblLib distribution, including archives usable without GAP.
if which("dpkg-query"):
    p = subprocess.run(["dpkg-query", "-W", "-f=${binary:Package} ${db:Status-Abbrev}\n",
                        "gap*", "sagemath*"], capture_output=True, text=True)
    print("System GAP packages:", p.stdout.strip() or "none")
for base in {Path.cwd(), Path(sys.prefix), Path(sys.base_prefix),
             Path("/usr"), Path("/usr/local"), Path("/opt/homebrew"), Path("/opt")}:
    if not base.is_dir():
        continue
    for pat in ("share/gap*/pkg/*", "lib/gap*/pkg/*", "gap*/pkg/*",
                "share/sagemath*/gap*/pkg/*", "Cellar/gap/*/lib/gap*/pkg/*",
                "bin/gap*", "bin/sage", "gap*/bin/gap*",
                "*[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*", "gap-character-tables*"):
        for path in base.glob(pat):
            if ("ctbllib" in path.name.lower() or "character-tables" in path.name.lower()
                or path.name in ("gap", "gap.sh", "sage")):
                print("Local software/data:", path)

# Independent certificate for the D5 subgroup: its torus is killed by
# the fundamental weight at a deleted end node. Thus on the 27-dimensional
# minuscule module some weight is 1, or in mu_3 after changing central lift.
A = 2*np.eye(6,dtype=np.int16)
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
I = np.eye(6,dtype=np.int16)
S = []
for i in range(6):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def weight_orbit(row):
    seen,todo = {tuple(row)},[row]
    while todo:
        a = todo.pop()
        for i in range(6):
            b = a-a[i]*A[i]
            key = tuple(b)
            if key not in seen:
                seen.add(key)
                todo.append(b)
    return np.array(sorted(seen), dtype=np.int64)

weights = weight_orbit(I[0])
roots = weight_orbit(A[0])
assert (len(weights),len(roots)) == (27,72)

W,todo = {I.tobytes()},[I]
while todo:
    a = todo.pop()
    for s in S:
        b = s@a
        k = b.tobytes()
        if k not in W:
            W.add(k)
            todo.append(b)
assert len(W)==51840
mass, eigen_miss, pure, root_data = Counter(), Counter(), Counter(), Counter()
ntypes = 0
while W:
    w = np.frombuffer(W.pop(),dtype=np.int16).reshape(6,6)
    todo,count = [w],0
    while todo:
        a = todo.pop()
        count += 1
        for s in S:
            b = s@a@s
            k = b.tobytes()
            if k in W:
                W.remove(k)
                todo.append(b)
    ntypes += 1
    M = -2*Matrix(w.tolist())-Matrix.eye(6)
    B = M.inv()
    m = lcm(*(int(x.q) for x in B))
    gens = [tuple(int(m*x)%m for x in B[:,i]) for i in range(6)]
    zero = (0,)*6
    pts,todo = {zero},[zero]
    while todo:
        x = todo.pop()
        for v in gens:
            y = tuple((a+b)%m for a,b in zip(x,v))
            if y not in pts:
                pts.add(y)
                todo.append(y)
    assert len(pts)==abs(int(M.det()))
    atom = Q(count,51840*len(pts))
    for v in pts:
        x = np.array(v,dtype=np.int64)
        n = m//gcd(m,*map(int,A@x))  # order modulo the full rational centre
        r = int(np.count_nonzero((roots@x)%m==0))
        miss = bool(np.all((3*(weights@x))%m != 0))
        mass[n] += atom
        pure[n] += atom/Q(2**r)  # |unipotents in C_sc(s)| = 2^(number of roots)
        if miss:
            eigen_miss[n] += atom
        if n in (7,9,11,33):
            root_data[n,r,miss] += atom
assert ntypes==25 and sum(mass.values())==1

G = 2**36 * prod([4095,513,255,63,33])
target = Q(89,325)
print("D5 deleted-node weight test by projective odd-part order:", sorted(eigen_miss.items()))
bound = sum(eigen_miss.values())
print("D5 eigenvalue certificate:",bound,"margin",bound-target,"count",bound*G)
print("Jordan series (odd part, number of centralizing roots, weight test excludes):",
      sorted(root_data.items()))
print("Pure odd-order proportions:",{n:pure[n] for n in (7,9,11,13,17,19,33)})
print("F4, just primes 11 and 19:",sum(mass[n] for n in mass if n%11==0 or n%19==0))
normalizer = Q(10)/pure[11]
assert normalizer == 330
print("|N_G(Sylow 11)| from pure order-11 count:",normalizer)
# In Omega^-_10(2), an order-11 element acts irreducibly on the natural
# module, so it centralizes no nontrivial 2-element.
sub = mass[13]+mass[19]+mass[11]-pure[11]
print("D5 orders divisible by 13 or 19, or even with odd part 11:",sub,
      "remaining gap",target-sub)
```
