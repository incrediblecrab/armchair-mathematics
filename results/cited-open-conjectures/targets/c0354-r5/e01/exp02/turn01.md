```python
from functools import cache
from itertools import accumulate
from math import comb
from fractions import Fraction
import numpy as np

@cache
def tails(m):
    return tuple(accumulate(comb(m, k) for k in range(m + 1)))

def L(m, r):
    return 0 if r < 0 else tails(m)[min(m, r)]

@cache
def katona(m, t):
    e = (m - t) % 2
    return L(m - e, (m - e - t) // 2) << e

@cache
def benchmark(n, p, q):
    return max((katona(m, p) * katona(n-m, q), m)
               for m in range(p, n-q+1))

def expand(D):
    k = D.shape[0]
    V = np.zeros((k+2, k), dtype=object)
    for s in range(3):
        np.maximum(V[s:s+k], D, out=V[s:s+k])
    W = np.zeros((k+2, k+2), dtype=object)
    for s in range(3):
        np.maximum(W[:, s:s+k], V, out=W[:, s:s+k])
    return W

def solve(p, q, a, c, b, trace=False):
    A, B = a-p, b-q
    history = []
    D = None
    for i in range(c//2, -1, -1):
        j = c-i
        # u=A-2R_i, v=B-2T_i. Reflection gives 2R_j=A+u, 2T_j=B+v.
        U = range(j-i+1)
        def vec(m, base, s):
            return np.array([L(m, (base+s*u)//2) for u in U], dtype=object)
        score = np.outer(vec(a,A,-1), vec(b,B,1))
        if i != j:
            score += np.outer(vec(a,A,1), vec(b,B,-1))
        score *= comb(c,i)
        D = score if D is None else expand(D) + score
        if trace:
            history.append(D)
    opt = D.max()
    if not trace:
        return opt
    u, v = map(int, np.unravel_index(D.argmax(), D.shape))
    R, T = [None]*(c+1), [None]*(c+1)
    for i, layer in enumerate(reversed(history)):
        j = c-i
        R[i], R[j] = A-u, A+u
        T[i], T[j] = B-v, B+v
        if i < c//2:
            P = history[-2-i]
            _, u, v = max((P[x,y], x, y)
                          for x in range(max(0,u-2), min(u+1,len(P)))
                          for y in range(max(0,v-2), min(v+1,len(P))))
    x = [min(a, r//2) for r in R]
    y = [min(b, r//2) for r in reversed(T)]
    active = [i for i in range(c+1) if min(x[i], y[i]) >= 0]
    size = sum(comb(c,i)*L(a,x[i])*L(b,y[i]) for i in active)
    min_int = min(max(0,a-x[i]-x[j])+max(0,i+j-c) for i in active for j in active)
    min_omit = min(max(0,b-y[i]-y[j])+max(0,c-i-j) for i in active for j in active)
    assert size == opt and min_int >= p and min_omit >= q
    return dict(params=(p,q,a,c,b), twice_R=R, twice_T=T, size=size,
                min_intersection=min_int, min_common_omission=min_omit,
                product_size_and_split=benchmark(a+b+c,p,q))

def run():
    ties = losses = 0
    closest = furthest = None
    for t in range(2,81):
        for h in range(1,t//2+1):
            a, c = 2*t-h, 2*h+1
            n = 2*a+c
            opt = solve(t,t,a,c,a)
            prod, split = benchmark(n,t,t)
            if opt > prod:
                print("WIN", solve(t,t,a,c,a,True), flush=True)
                return
            if opt == prod:
                ties += 1
            else:
                losses += 1
                item = (Fraction(opt,prod),t,h,opt,prod,split)
                closest = item if closest is None else max(closest,item)
                furthest = item if furthest is None else min(furthest,item)
            if t in (2,3,4,8,16,32) and h in (1,t//2):
                print("sample t h n DP product split:", t,h,n,opt,prod,split)
        if t % 20 == 0:
            print("through t:", t, "ties:", ties, "below:", losses, flush=True)
    print("closest strict loss and furthest loss (ratio,t,h,DP,product,split):")
    print(closest)
    print(furthest)

run()
```
