```python
from itertools import product
from math import comb
from collections import Counter
import sympy as sp

def phase_counts(b, t):
    # Insert labels in increasing order. A run of new largest labels h
    # can follow the start (if h<=c), or any occurrence of h-1 or h-2.
    p, c = len(b), 2-b[-1]
    dp = {(0, 0): [1]+[0]*t}
    for h in range(2*t+1):
        cap = int(h >= 1 and b[(h-1)%p] == 0) + b[h%p]
        nxt = {}
        for (u,v), poly in dp.items():
            slots = u+v+int(h <= c)
            for j in range((cap if slots else 0)+1):
                ways = comb(slots+j-1,j) if j else 1
                dst = nxt.setdefault((v,j), [0]*(t+1))
                for d in range(t+1-j):
                    dst[d+j] += ways*poly[d]
        dp = nxt
    return [sum(col) for col in zip(*dp.values())]

def direct(b,t):
    caps = Counter(i-b[(i-1)%len(b)] for i in range(1,2*t+2))
    ans = [0]*(t+1)
    def visit(d, bound):
        ans[d] += 1
        if d < t:
            for h in range(bound+1):
                if caps[h]:
                    caps[h] -= 1
                    visit(d+1,h+2)
                    caps[h] += 1
    visit(0,2-b[-1])
    return ans

def phases(b):
    return [b[i:]+b[:i] for i in range(len(b))]

def levels(b,t):
    A = [sum(col) for col in zip(*(phase_counts(r,t) for r in phases(b)))]
    return [A[0]]+[v-u for u,v in zip(A,A[1:])]

def denom(a,p):
    rows = range(2*p+1,3*p+1)
    M = sp.Matrix([[a[n-i] for i in range(1,p+1)] for n in rows])
    z = sp.Matrix([-a[n] for n in rows])
    R, piv = M.row_join(z).rref()
    if p in piv:
        return None
    # Earliest independent columns span the RHS; free variables set to zero.
    q = [sp.Integer(1)]+[sp.Integer(0)]*p
    for i,j in enumerate(piv):
        q[j+1] = R[i,p]
    while len(q)>1 and not q[-1]:
        q.pop()
    return q

def conv(a,q,n):
    return sum(a[n-i]*q[i] for i in range(min(n+1,len(q))))

for b in product(range(2),repeat=4):
    assert phase_counts(b,8) == direct(b,8)
assert levels((1,0),8) == [2,1,3,7,15,33,71,155,335]

def search(lo,hi):
    for p in range(lo,hi+1):
        dist = Counter()
        for b in product(range(2),repeat=p):
            r = phases(b)
            if min(r)!=b or len(set(r))!=p:
                continue
            a = levels(b,3*p)
            q = denom(a,p)
            if q is None:
                print("inconsistent degree bounds:",b,a,flush=True)
                return
            dist[len(q)-1] += 1
            if len(q)-1 < p:
                u = [conv(a,q,n) for n in range(2*p+1)]
                ext = levels(b,4*p)
                print("candidate", ''.join(map(str,b)), "p",p,
                      "\na =",a,"\nQ =",q,"\nU =",u,
                      "\nadditional residuals =",[conv(ext,q,n) for n in range(3*p+1,4*p+1)],
                      "\nprior degree counts this period =",dict(dist),flush=True)
                return
        print("p =",p,"denominator-degree counts =",dict(dist),flush=True)

search(3,9)
```
