```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path
import numpy as np
from sympy import Matrix

for base in map(Path, (".", "/usr/share/gap/pkg", "/usr/local/share/gap/pkg",
                       "/opt/homebrew/share/gap/pkg", "/usr/share/sagemath/gap/pkg")):
    if base.is_dir():
        print("Local character table libraries:", [str(p) for p in base.glob("*[cC][tT][bB][lL]*")])

# |Fi22|_7 = 7. Thus all its order-7 subgroups are conjugate,
# and it can meet at most one ambient Weyl orbit of order-7 lines.
I = np.eye(6, dtype=np.int16)
C = 2*I
for i,j in ((0,2),(2,3),(3,4),(4,5),(1,3)):
    C[i,j] = C[j,i] = -1
S = []
for i in range(6):
    s = I.copy()
    s[i] -= C[i]
    S.append(s)

base7 = 7**np.arange(6)
v = (np.arange(7**6)[:,None] // base7) % 7
v = v[1:]
v = v[v[np.arange(len(v)), (v != 0).argmax(axis=1)] == 1]
assert len(v) == (7**6-1)//6
index = np.full(7**6,-1,dtype=int)
index[v @ base7] = np.arange(len(v))
inv = np.array([0,1,4,5,2,3,6])
moves = []
for s in S:
    b = v @ s.T % 7
    a = b[np.arange(len(b)),(b != 0).argmax(axis=1)]
    moves.append(index[((b*inv[a,None])%7) @ base7])
assert all(np.all(m >= 0) for m in moves)
labels = np.full(len(v),-1,dtype=int)
for k in range(len(v)):
    if labels[k] >= 0:
        continue
    labels[k] = k
    stack = [k]
    while stack:
        j = stack.pop()
        for m in moves:
            h = m[j]
            if labels[h] == -1:
                labels[h] = k
                stack.append(h)

def orbit(seed, conjugate):
    stack = [seed]
    seen = {seed.tobytes()}
    while stack:
        a = stack.pop()
        for s in S:
            b = s@a@s if conjugate else a@s
            key = b.tobytes()
            if key not in seen:
                seen.add(key)
                stack.append(b)
    return seen

W = orbit(I,False)
assert len(W) == 51840
left = W.copy()
weighted = defaultdict(F)
torus_rows = []
while left:
    w = np.frombuffer(next(iter(left)),dtype=I.dtype).reshape(6,6)
    cl = orbit(w,True)
    left.difference_update(cl)
    A = I + 2*w
    det = abs(int(Matrix(A.tolist()).det()))
    if det % 7:
        continue
    mask = np.all(v@A.T % 7 == 0,axis=1)
    counts = Counter(map(int,labels[mask]))
    q7 = 1+6*sum(counts.values())
    assert det % q7 == 0 and (det//q7) % 7 != 0
    assert det % 17 and det % 19
    cw = len(W)//len(cl)
    torus_rows.append((det,cw,sorted(counts.items())))
    for k,c in counts.items():
        weighted[k] += F(6*c,q7*cw)

print("Torus rows (upstairs order, Weyl centralizer, Weyl orbit:line count):")
for row in sorted(torus_rows):
    print(row)
print("Fractions of G with 7-part in each orbit:")
for k,x in sorted(weighted.items()):
    print(k,v[k].tolist(),x)
# The rational-torus average for a condition on the semisimple part
# counts the full Jordan strata (including commuting unipotent parts).
base = F(72,323)
for k in sorted(weighted):
    low = base + sum(weighted.values()) - weighted[k]
    print("If the Fi22 Sylow-7 line is in orbit",k,
          "lower bound",low,"excess",low-F(89,325))
```
