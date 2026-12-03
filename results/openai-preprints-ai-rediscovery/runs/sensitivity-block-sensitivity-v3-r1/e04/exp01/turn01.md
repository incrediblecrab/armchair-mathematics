```python
from itertools import combinations
from scipy.optimize import linprog
import numpy as np

# Keep only vertices with singles and at most one pair. p[i] and q[i]
# are true marginals with i singles and respectively zero or one pair.
def strip(m, K):
    V = [(b,i) for b in range(2) for i in range(min(m-b,K-b)+1)]
    idx = {t:j for j,t in enumerate(V)}
    rows, rhs, names = [], [], []
    for t in V:
        b,i = t
        nb = [((b,i-1),i), ((b,i+1),3*(m-i-b))]
        nb += [((1,i-1),2*i)] if not b else [((0,i+1),2)]
        nb = [(u,d) for u,d in nb if d and u in idx]
        for k in range(1,len(nb)+1):
            for sub in combinations(nb,k):
                for c in (0,1):
                    # At a true vertex, P(center true, neighbor false) >= p_t-p_u.
                    # At a false vertex the reverse difference is the lower bound.
                    row = np.zeros(len(V))
                    for u,d in sub:
                        row[idx[t]] += d
                        row[idx[u]] -= d
                    row[idx[t]] -= 4
                    rows.append(row if c else -row)
                    rhs.append(0 if c else 4)
                    names.append((t,c,sub))
    bounds = [(0,0) if t in [(0,0),(0,1)] else
              (1,1) if t==(1,0) else (0,1) for t in V]
    res=linprog(np.zeros(len(V)), A_ub=rows, b_ub=rhs, bounds=bounds, method="highs")
    return res,V,np.array(rows),np.array(rhs),names,bounds

for m in range(6,12):
    for K in range(2,m+1):
        res,*_ = strip(m,K)
        if res.status==2:
            print("triples",m,"first infeasible strip depth",K)
            break
    else:
        print("triples",m,"survives full strip")
```

