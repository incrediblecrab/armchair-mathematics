```python
import itertools, numpy as np
from collections import Counter
from scipy.optimize import linprog

# Fix the triangle 0->1->2->0. Each LP uses all local dual variables,
# not a sample of extreme rays.
def matrix(A):
    return A - ((A @ A > 0) & (A == 0)).astype(int)

def strong(A):
    B = A | np.eye(len(A), dtype=int)
    for k in range(len(A)):
        B |= B[:, k, None] & B[None, k, :]
    return bool(B.all())

def blocks(A):
    M = matrix(A)
    out = []
    for mask in range(1,8):
        D = [i for i in range(len(A)) if i >= 3 or not (mask >> i & 1)]
        out.append((D, matrix(A[np.ix_(D,D)]), M[D,:3]))
    return out

def glue(bs):
    n = sum(len(d) for d,m,c in bs)
    U = np.zeros((n+3,n), dtype=int)
    k = 0
    for d,m,c in bs:
        t = k+len(d)
        U[k:t,k:t] = m.T
        U[n:,k:t] = c.T
        k = t
    ans = linprog(np.zeros(n), A_ub=U,b_ub=np.zeros(n+3),
                  A_eq=np.ones((1,n)),b_eq=[1],method='highs')
    assert ans.status in (0,2), ans.message
    return ans

def examine(A, cnt):
    if not strong(A): return False
    cnt['strong'] += 1
    bs = blocks(A)
    if glue(bs[:6]).success:
        cnt['proper feasible'] += 1
        return False
    cnt['proper infeasible'] += 1
    g = glue(bs)
    if not g.success: return False
    cnt['gain'] += 1
    print('candidate arcs', list(zip(*np.nonzero(A))), flush=True)
    p = 0
    for mask,(d,m,c) in enumerate(bs,1):
        print('mask',mask, 'dual', list(zip(d,g.x[p:p+len(d)].round(6))))
        p += len(d)
    return True

def run():
    rng = np.random.default_rng(6259)
    for n in range(4,13):
        pairs = [(i,j) for i in range(n) for j in range(max(3,i+1),n)]
        samples = (itertools.product(range(3),repeat=len(pairs)) if n<=5
                   else (rng.choice(3,len(pairs),p=[1-q,q/2,q/2])
                         for q in rng.uniform(.38,.99,3600)))
        cnt = Counter()
        for a in samples:
            A = np.zeros((n,n),dtype=int)
            A[0,1] = A[1,2] = A[2,0] = 1
            for (i,j),z in zip(pairs,a):
                if z==1: A[i,j]=1
                elif z==2: A[j,i]=1
            if examine(A,cnt):
                print(n,dict(cnt))
                return
        print(n,dict(cnt),flush=True)
run()
```
