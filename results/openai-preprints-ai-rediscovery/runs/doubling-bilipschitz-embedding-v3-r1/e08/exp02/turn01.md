```python
import numpy as np
from itertools import product
from scipy.spatial import HalfspaceIntersection
from scipy.optimize import linprog

# In a rectangular binary cube, XOR translations preserve every distance.
# Average the normalized demand masses under translations, leaving one
# variable per nonempty difference mask. Enumerate the vertices of the
# pinned 1-Lipschitz ball to impose all potential constraints in one LP.
def cube(sides):
    sides = np.array(sides, dtype=float)
    n = 2**len(sides)
    labels = np.arange(n)
    length = np.sqrt(((labels[:, None] >> np.arange(len(sides))) % 2) @ (sides**2))
    E = np.eye(n)[:, 1:]
    H = np.array([np.r_[E[i] - E[j], -length[i ^ j]]
                  for i in labels for j in labels if i != j])
    V = HalfspaceIntersection(H, np.zeros(n-1)).intersections
    V = np.column_stack((np.zeros(len(V)), V))
    profiles = np.stack([np.abs(V - V[:, labels ^ m]).mean(axis=1)/length[m]
                         for m in labels[1:]], axis=1)
    A = np.unique(profiles.round(11), axis=0)
    sol = linprog(np.r_[np.zeros(n-1), 1.],
                  A_ub=np.column_stack((A, -np.ones(len(A)))), b_ub=np.zeros(len(A)),
                  A_eq=[np.r_[np.ones(n-1), 0.]], b_eq=[1.], bounds=(0, None))
    assert sol.success
    w = sol.x[:-1]
    t = (profiles @ w).max()
    print("sides", sides, "M* ~", round(t, 9), "antipodal only", round(A[:, -1].max(), 9))
    print("  normalized masses", {int(i+1): round(a, 7) for i,a in enumerate(w) if a > 1e-7})
    if len(set(sides)) == 1:
        counts = np.array([int(m).bit_count() for m in labels[1:]])
        # Average dual profiles under coordinate permutations as well.
        for j in np.flatnonzero(-sol.ineqlin.marginals > 1e-7):
            print("  dual mass", round(-sol.ineqlin.marginals[j], 7), "profile by Hamming length",
                  [round(A[j, counts == k].mean(), 7) for k in range(1, len(sides)+1)])

for s in [[1,1], [1,1,1], [1,1,0.5], [1,1,0.25], [1,0.5,0.25]]:
    cube(s)
```
