```python
from itertools import product
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

word = 0xe0ecea7f01a8c8f8
X = np.arange(64)
f = np.array([1 - 2*((word >> int(x)) & 1) for x in X])
spin = np.array([[1 - 2*((int(x) >> i) & 1) for x in X] for i in range(6)])
wal = np.array([sum(int(y)*(-1)**((m & int(x)).bit_count()) for x,y in zip(X,f))
                for m in range(64)])
supp = np.flatnonzero(wal)
a = wal[[1 << i for i in range(6)]] / 64
active = np.flatnonzero(a)
faces = list(product((-1,0,1), repeat=6))  # 0 free, nonzero entries are fixed spins
B = np.array(faces).T
fix = (B != 0).astype(int)
cover = np.array([np.all((b[:,None] == 0) | (spin == b[:,None]), axis=0)
                  for b in B.T]).T
size = cover.sum(axis=0)
mu = f @ cover / size
cost = (mu - f.mean())**2
inc = np.array([[(m >> i) & 1 for m in supp] for i in range(6)])
F,K = len(faces),len(supp)
eq = np.block([[cover * (64/size), np.zeros((64,K))],
               [(B*mu)[active], np.zeros((len(active),K))],
               [np.zeros((1,F)), np.ones((1,K))]])
rhs = np.r_[np.ones(64), a[active], 1]
print("mean", Q(f.mean()), "singletons", list(map(Q,a)),
      "support", [(int(m),Q(int(wal[m]),64)) for m in supp])
for j in (8,1,2,3,4,5,6,7):
    tau = j/8
    # w_F is the probability of drawing face F; minimize V instead of capping it.
    ub = np.hstack((tau*fix[active], -inc[active]))
    res = linprog(np.r_[cost, np.zeros(K)], A_ub=ub, b_ub=np.zeros(len(active)),
                  A_eq=eq, b_eq=rhs, bounds=(0,None), method="highs-ds")
    if not res.success:
        print(j, res.message)
        continue
    w,p = res.x[:F], res.x[F:]
    print("tau", Q(tau), "min V approx", res.fun, "fits", res.fun <= tau+1e-9,
          "positive faces/masks", sum(w > 1e-9), sum(p > 1e-9))
    if res.fun <= tau+1e-9:
        print("  h", np.round(fix@w,6), "q", np.round(inc@p,6))
```

