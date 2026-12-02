```python
import os, gzip, json, glob, math, time
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from importlib.util import find_spec

matches = glob.glob("./centroid7-yao_fslz/summary.json.gz")
assert len(matches) == 1
work = os.path.dirname(matches[0])
def load(name):
    with gzip.open(os.path.join(work, name + ".json.gz"), "rt") as f:
        return json.load(f)
def save(name, value):
    with gzip.open(os.path.join(work, name + ".json.gz"), "wt") as f:
        json.dump(value, f, separators=(",", ":"), default=int)

print("arithmetic backends:", {x: bool(find_spec(x)) for x in ["flint","gmpy2","fpylll","cypari2"]}, flush=True)
sizes = []
for ch in load("types"):
    sizes.append(1+sum(sizes[i] for i in ch))
nulls, exc = load("summary")

def primitives(M):
    for j in range(M.cols):
        col = M[:, j]
        d = math.lcm(*(int(t.q) for t in col))
        a = [int(x*d) for x in col]
        g = math.gcd(*a)
        M[:, j] = sp.Matrix([x//g for x in a])
    return M

# Normalize the basis before lattice operations: each independent set of
# coordinate rows becomes diagonal, without relying on its lattice index.
def systematic(E):
    piv = E.T.to_DM().rref_den()[2]
    inv, den = E[list(piv), :].to_DM().inv_den()
    B = (E.to_DM()*inv).to_Matrix()
    B = primitives(B)
    assert B.rank() == E.cols if E.cols <= 5 else True
    return B

for k, n, r, h, m in exc:
    E = systematic(sp.Matrix(load("E"+str(k))))
    K = systematic(sp.Matrix(load(f"K{k}r{r}")))
    A = sp.Matrix(load("A"+str(k)))
    AK = A*K
    jj = list(AK.to_DM().rref_den()[2])
    assert len(jj) == h and A*E == sp.zeros(A.rows,E.cols)
    B = K[:, jj].row_join(E)
    # First h columns distinguish K/E; HNF identifies the entire lattice
    # of integer-valued characters that ignore the E coordinates.
    H = hermite_normal_form(B.T)
    assert H.shape == (m,m) and H[h:, :h].is_zero_matrix
    # The jth character sends d=B*v to (H[:h,:h].T*v[:h])[j].
    # The transformed first coordinates are integers for every integral d.
    U = H[:h,:h].T
    save(f"B{k}r{r}", B.tolist())
    save(f"U{k}r{r}", U.tolist())
    print((k,n), "dims", (h,m), "basis bits",
          max(abs(int(x)).bit_length() for x in B),
          "quotient-character bits", max(abs(int(x)).bit_length() for x in U),
          flush=True)
```
