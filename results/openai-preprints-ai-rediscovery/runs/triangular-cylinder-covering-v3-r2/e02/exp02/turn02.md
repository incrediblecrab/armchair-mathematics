```python
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np

# Both meshes reduce to layers of height k and width N-k, with
# left edge L=2*k-N. Seek two unit matchings per layer that NEVER
# reuse an (i,j) pixel, giving a half-integral lower certificate.
# For N odd or N divisible by 4, use i=L+j and i=L+(j xor 1).
# The exceptions to that explicit construction have N=2 mod 4.
def double_matching(N):
    boxes = [(k,i,j) for k in range(1,N)
             for i in range(2*k-N,k) for j in range(k)]
    ids, lb, ub, rows, cols = {}, [], [], [], []
    def add(key, lo, hi, col):
        if key not in ids:
            ids[key] = len(ids)
            lb.append(lo)
            ub.append(hi)
        rows.append(ids[key])
        cols.append(col)
    for col,(k,i,j) in enumerate(boxes):
        add(('xy',i,j), 0, 1, col)
        add(('x',k,i), 2 if N-k <= k else 0, 2, col)
        add(('y',k,j), 2 if k <= N-k else 0, 2, col)
    A = coo_matrix((np.ones(len(rows)),(rows,cols)),
                   shape=(len(ids),len(boxes))).tocsr()
    res = milp(np.zeros(len(boxes)), integrality=np.ones(len(boxes)),
               bounds=Bounds(0,1), constraints=LinearConstraint(A,lb,ub),
               options={'time_limit':30})
    print('N', N, res.message, flush=True)
    if res.x is None:
        return
    chosen = [b for b,v in zip(boxes,res.x) if v>.5]
    assert len({(i,j) for k,i,j in chosen}) == len(chosen)
    for k in range(1,N):
        pairs = [(i,j) for h,i,j in chosen if h==k]
        assert len(pairs) == 2*min(k,N-k)
        assert all(sum(a==i for a,b in pairs)<=2 for i in range(2*k-N,k))
        assert all(sum(b==j for a,b in pairs)<=2 for j in range(k))
        if N in (6,10):
            # compact per-row bit masks of x positions relative to L
            print(k, [sum(1<<(i-(2*k-N)) for i,b in pairs if b==j)
                      for j in range(k)])
for N in (2,6,10,14):
    double_matching(N)
```
