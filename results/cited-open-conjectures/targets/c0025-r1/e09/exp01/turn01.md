```python
from collections import Counter, deque
from pathlib import Path
from shutil import which
import subprocess
import numpy as np

gap = which("gap")
print("GAP:", gap)
if gap:
    probe = '''LoadPackage("ctbllib");;
for name in ["F4(2)", "2E6(2)"] do
  t := CharacterTable(name);;
  if t <> fail then
    Print(name, " classes=", NrConjugacyClasses(t), "\\n");
    if HasMaxes(t) then Print("maxes=", Maxes(t), "\\n"); fi;
  else Print(name, " unavailable\\n"); fi;
od;
QUIT;
'''
    r = subprocess.run([gap, "-q", "-b"], input=probe, text=True,
                       capture_output=True, timeout=60)
    print(r.stdout, r.stderr)
else:
    for root in [Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")]:
        if root.is_dir():
            print("local table resources:", [p.name for p in root.iterdir()
                  if any(s in p.name.lower() for s in ("ctbl", "chevie", "f4", "e6", "atlas"))])

# Matrices on Dynkin labels. Relative nodes 1,2,3,4 run long to short.
A = np.array([[2,-1,0,0],[-1,2,-1,0],[0,-2,2,-1],[0,0,-1,2]], dtype=np.int16)
I = np.eye(4, dtype=np.int16)
S = [I - np.outer(A[:,i], I[i]) for i in range(4)]
W, words, index = [I], [()], {I.tobytes(): 0}
for w, word in zip(W, words):
    for i, s in enumerate(S):
        v = w @ s
        key = v.tobytes()
        if key not in index:
            index[key] = len(W)
            W.append(v)
            words.append(word + (i,))
assert len(W) == 1152

unseen = set(range(len(W)))
classes = []
while unseen:
    j = min(unseen)
    orb, todo = {j}, deque([j])
    while todo:
        w = W[todo.popleft()]
        for s in S:
            k = index[(s @ w @ s).tobytes()]
            if k not in orb:
                orb.add(k)
                todo.append(k)
    unseen -= orb
    classes.append((j, len(orb)))
assert len(classes) == 25

sizes = np.array([n for _, n in classes], dtype=np.int64)
perms = []
for k in range(4):
    pts = np.unique(np.stack([w[:, k] for w in W]), axis=0).T
    fixed = np.array([np.all(W[j] @ pts == pts, axis=0).sum() for j, _ in classes])
    perms.append(fixed)
    stabilizer = [j for j, w in enumerate(W) if np.array_equal(w[:,k], I[:,k])]
    assert len(stabilizer) * pts.shape[1] == len(W)
    print("omit relative node", k+1, "W-degree", pts.shape[1],
          "W-character value histogram (by elements)", dict(sorted(
              (int(x), int(sizes[fixed == x].sum())) for x in set(fixed))))
    for group, parameters in [("F4(2)", (2,2,2,2)), ("2E6(2)", (2,2,4,4))]:
        # In twisted E6 nodes 1,2,3,4 denote {2},{4},{3,5},{1,6} (Bourbaki).
        weights = [1]
        for word in words[1:]:
            w = I
            for i in word:
                w = w @ S[i]
            parent = index[(w @ S[word[-1]]).tobytes()]
            weights.append(weights[parent] * parameters[word[-1]])
        numerator = sum(weights)
        denominator = sum(weights[j] for j in stabilizer)
        degree, rem = divmod(numerator, denominator)
        assert not rem
        print(" ", group, "chambers", numerator, "residue", denominator, "degree", degree)

X = np.array(perms)
gram = (X * sizes) @ X.T
assert np.all(gram % len(W) == 0)
print("exact Gram matrix of the four principal-series permutation characters:")
print(gram // len(W))
```
