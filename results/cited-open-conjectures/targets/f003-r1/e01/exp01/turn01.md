```python
import shutil
import subprocess
from collections import deque
from importlib.util import find_spec

import numpy as np

def medial_quotient(T):
    n = len(T)
    parent = list(range(n))
    todo = deque()

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def join(x, y):
        a, b = root(x), root(y)
        if a != b:
            parent[b] = a
            todo.append((x, y))

    lhs = T[T[:, :, None, None], T[None, None, :, :]]
    rhs = lhs.swapaxes(1, 2)
    failures = np.count_nonzero(lhs != rhs)
    for code in np.unique(n * lhs + rhs):
        join(*divmod(int(code), n))
    while todo:
        a, b = todo.popleft()
        for k in range(n):
            join(T[a, k], T[b, k])
            join(T[k, a], T[k, b])

    _, reps, pi = np.unique([root(i) for i in range(n)],
                            return_index=True, return_inverse=True)
    Q = pi[T[np.ix_(reps, reps)]]
    assert np.array_equal(pi[T], Q[pi[:, None], pi[None, :]])
    return failures, pi, Q

def row_basis(A, p):
    A = A.copy() % p
    r = 0
    for j in range(A.shape[1]):
        nz = np.flatnonzero(A[r:, j])
        if not len(nz):
            continue
        s = r + nz[0]
        A[[r, s]] = A[[s, r]]
        A[r] = A[r] * pow(int(A[r, j]), -1, p) % p
        A[r+1:] = (A[r+1:] - A[r+1:, j:j+1] * A[r]) % p
        r += 1
    return A[:r]

def square_series(T, pi, p):
    n = len(T)
    E = np.eye(n, dtype=np.int64)
    first = {}
    rows = []
    for i, f in enumerate(pi):
        if f in first:
            rows.append(E[i] - E[first[f]])
        else:
            first[f] = i
    B = np.array(rows, dtype=np.int64).reshape(-1, n) % p
    dims = [len(B)]
    tensor = E[T]
    while len(B):
        products = np.einsum('ai,ijk,bj->abk', B, tensor, B, optimize=True)
        C = row_basis(products.reshape(-1, n), p)
        assert len(row_basis(np.vstack((B, C)), p)) == len(B)
        dims.append(len(C))
        if len(C) == len(B):
            break
        B = C
    return dims

def check(T):
    n = len(T)
    ix = np.arange(n)
    assert np.array_equal(T.diagonal(), ix)
    assert np.all(np.sort(T, axis=0) == ix[:, None])
    assert np.all(np.sort(T, axis=1) == ix[None, :])
    for z in ix:
        s = T[:, z]
        assert np.array_equal(s[T], T[np.ix_(s, s)])

# Galkin tables: (i,a)*(j,b)=(2j-i,-a+mu(i-j)b+tau(i-j)).
# Nonzero tau(2) are equivalent by rescaling the second coordinate.
for p in (5, 7, 11):
    n = 3*p
    i, a = np.divmod(np.arange(n)[:, None], p)
    j, b = np.divmod(np.arange(n)[None, :], p)
    d = (i-j) % 3
    for c in (0, 1):
        T = p*((2*j-i) % 3) + ((-a + np.where(d == 0, 2, -1)*b
                                 + c*(d == 2)) % p)
        check(T)
        failures, pi, Q = medial_quotient(T)
        print("Galkin", (n, c), "failed medial quadruples", failures,
              "fiber sizes", np.bincount(pi).tolist(),
              "kernel dimensions", {q: square_series(T, pi, q) for q in (3, p)},
              "quotient augmentation dimensions mod 3",
              square_series(Q, [0]*len(Q), 3), flush=True)

# Determine whether the full offline census or transitive-group library
# is available, without treating the Galkin family as the full census.
print("local backends:",
      {s: bool(find_spec(s)) for s in ("sage", "libgap", "gappy")},
      {s: shutil.which(s) for s in ("gap", "sage")}, flush=True)
if shutil.which("gap"):
    probe = r'''
for pkg in ["rig","rightquasigroups","transgrp"] do
  Print(pkg, ": ", LoadPackage(pkg), "\n");
od;
Print("catalogue functions: ", Filtered(NamesGVars(), x ->
  PositionSublist(LowercaseString(x),"quandle") <> fail and
  ForAny(["small","connected","library","number"], w ->
    PositionSublist(LowercaseString(x),w) <> fail)), "\n");
if IsBound(NrTransitiveGroups) then
  Print("transitive group counts: ", List([15,21,33], NrTransitiveGroups), "\n");
fi;
QUIT;
'''
    result = subprocess.run(["gap", "-q", "-b"], input=probe, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=45)
    print(result.stdout)
```
