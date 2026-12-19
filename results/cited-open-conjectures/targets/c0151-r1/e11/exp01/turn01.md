```python
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from functools import reduce
from math import gcd, lcm, prod
import numpy as np
import sympy as sp
import networkx as nx
from scipy.optimize import linprog

# h(x) = 1/16 + (x-3) sum_{j=0}^3 c_j x^j.
# Store each necessary inequality as a primitive integer row a.c <= b.
rows = {}

def add(a, b, label):
    v = list(map(F, [*a, b]))
    d = lcm(*(x.denominator for x in v))
    z = [int(x*d) for x in v]
    g = reduce(gcd, map(abs, z))
    if g:
        rows.setdefault(tuple(x//g for x in z), label)

def grid(d):
    for i in range(-2*d, 3*d):
        x = F(i, d)
        target = 1/(1+x)**2 if x >= 0 else F(0)
        add([(3-x)*x**j for j in range(4)], F(1,16)-target, ("h lower", str(x)))

def trace_row(M, label):
    a = [M[j+5]-M[j+4]-5*M[j+3]-3*M[j+2] for j in range(4)]
    add(a, 9-(M[4]+2*M[3]+M[2])/16, label)

def multipart(parts):
    # The normalized part quotient has characteristic coefficients
    # (1-k)e_k(4*parts/n); Newton sums give exactly its trace moments.
    w = [F(4*t, sum(parts)) for t in parts]
    r = len(w)
    q = [F(1)] + [(1-k)*sum(prod(s) for s in combinations(w,k)) for k in range(1,r+1)]
    M = [F(r)]
    for k in range(1,9):
        M.append(-sum(q[j]*M[k-j] for j in range(1,min(k-1,r)+1))
                 - (k*q[k] if k <= r else 0))
    trace_row(M, ("complete multipartite", parts))

def core(B, sizes, label):
    Q = np.array(B, dtype=object)*np.array(sizes, dtype=object)[None,:]
    X = np.eye(len(sizes), dtype=object)
    M = [F(len(sizes))]
    for k in range(1,9):
        X = X @ Q
        M.append(F(int(np.trace(X)))*(F(4,sum(sizes))**k))
    trace_row(M, label)

def test(stage):
    keys = list(rows)
    V = np.array([[float(F(z,max(map(abs,k)))) for z in k] for k in keys])
    # Find nonnegative multipliers cancelling all four unknowns.
    sol = linprog(V[:,4], A_eq=np.vstack((V[:,:4].T,np.ones(len(V)))),
                  b_eq=[0,0,0,0,1], bounds=(0,None), method="highs-ds")
    print(stage, "rows", len(keys), "dual objective", sol.fun, flush=True)
    if not sol.success or sol.fun >= -1e-10:
        return
    support = [keys[i] for i in np.flatnonzero(sol.x > 1e-10)]
    ns = sp.Matrix([s[:4] for s in support]).T.nullspace()
    assert len(ns) == 1
    v = ns[0]
    v *= sp.ilcm(*(x.q for x in v))
    if v[0] < 0:
        v = -v
    assert min(v) > 0
    total = v.T*sp.Matrix(support)
    assert list(total)[:4] == [0]*4 and total[4] < 0
    print("EXACT OBSTRUCTION: label | primitive row (a0,a1,a2,a3,b) | multiplier")
    for s,t in zip(support,v):
        print(rows[s], s, t)
    print("weighted sum:", list(total))
    raise SystemExit

add([3**j for j in range(4)], -F(1,32), "h'(3) <= -1/32")
grid(1)
for n in range(2,25):
    for r in range(2,min(4,n)+1):
        for s in combinations_with_replacement(range(1,n-r+2),r):
            if sum(s)==n and reduce(gcd,s)==1:
                multipart(s)
    if n in (4,6,8,12,16,24):
        test(("integer evaluation points; multipartite order through",n))

for d in (2,4,8,16,32):
    grid(d)
    test(("majorant grid denominator",d))

G = nx.from_graph6_bytes(rb"SnMz[\z|urZszXmvzs]|ELz~ldxn^lu|{")
t = (272,197,759,720,1064,998,1200,768,811,177,215,665,783,794,712,1079,1078,820,941,1029)
assert max(map(len,nx.find_cliques(G))) == 4
core(nx.to_numpy_array(G,dtype=int), [i*i for i in t], "recorded 20-cell weighted core")
test("including recorded weighted core")

V = np.array([[float(F(z,max(map(abs,k)))) for z in k] for k in rows])
s = linprog([0]*4,A_ub=V[:,:4],b_ub=V[:,4],bounds=[(None,None)]*4,method="highs")
print("sample-feasible coefficients, not a certificate:", s.x)
```
