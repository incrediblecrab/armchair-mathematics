```python
from collections import Counter
from fractions import Fraction as F
from itertools import product
import numpy as np

# If admissions are possible then m-k >= h+1. Thus m >= L+h-1,
# and among shifts 1,...,h only the last can wrap, by one position.
# The smallest admissible m therefore maximizes every conditional hit
# probability q_s, simultaneously. Test once per (r,h), not once per m.
def worst_circle(r, h):
    k, L = 3*r+3, 3*r+5
    m = max(2*h+1, L+h-1)
    B = ((1 << L)-1) ^ (1 << r) ^ (1 << (2*r+2))
    q = []
    for s in range(1, h+1):
        v = (B << s) & ((1 << m)-1) | (B >> (m-s))
        q.append(F(1, 1 << (v & ~B).bit_count()))
    lower = F(1)
    for x in q:
        lower *= (1-x)**2
    pairs = 2*sum((h-s)*x for s,x in enumerate(q, 1))
    if pairs < (h*h//4)*lower:
        return "pairs"
    if F(2)**(k-h-1+(2*h+k-1)//k) < lower:
        return "read-k"
    return "trace"

def exact_traces(r, pending):
    words = ["1"*r + a + "1"*(r+1) + b + "1"*(r+2)
             for a,b in product("01", repeat=2)]
    L, k = len(words[0]), 3*r+3
    states = sorted({w[:j] for w in words for j in range(L)})
    ix = {s:i for i,s in enumerate(states)}
    n = len(states)
    M = np.zeros((2,n,n), dtype=object)
    for i,s in enumerate(states):
        for c in "01":
            t = s+c
            hit = int(t in words)
            while t not in ix:
                t = t[1:]
            M[hit,i,ix[t]] += 1
    width = L+2*max(pending)+1
    z = 1 << width
    X = M[0]+z*M[1]
    P = [np.eye(n,dtype=object)]
    for _ in range(1,L):
        P.append(P[-1] @ (M[0]+M[1]))
    C = M.copy()
    cases, params = 0, 0
    best_trade = best_size = (F(-1), ())
    for h in range(1,max(pending)+1):
        C = X @ C @ X
        if h not in pending:
            continue
        for m in range(max(2*h+1,L+h-1), L+2*h+1):
            cases += 1
            base = 1 << (m-k)
            H = []
            for b in (0,1):
                w = int(np.sum(C[b]*P[m-2*h-1].T))
                H.append([(w >> (width*j)) & (z-1) for j in range(2*h+1)])
            assert sum(H[1]) == base and sum(H[0]) + base == 1 << m
            for u in range(1,h+1):
                params += 1
                A, R = sum(H[0][-u:]), sum(H[1][:u])
                record = (r,m,h,u,A,R,base)
                assert A < R, record
                if F(A,R) > best_trade[0]:
                    best_trade = F(A,R), record
                if F(base+A-R,base) > best_size[0]:
                    best_size = F(base+A-R,base), record
    return cases, params, best_trade, best_size

total = Counter()
for r in range(1,10):
    k = 3*r+3
    stats, pending = Counter(), []
    for h in range(r,2*(k+10)):
        method = worst_circle(r,h)
        stats[method] += 1
        if method == "trace":
            pending.append(h)
    total.update(stats)
    print("r",r,dict(stats),"trace h",pending,flush=True)
    if pending:
        print("trace (m,h) count, threshold count, max A/R, max size/base:",
              exact_traces(r,pending),flush=True)
print("totals over (r,h):",dict(total))
```
