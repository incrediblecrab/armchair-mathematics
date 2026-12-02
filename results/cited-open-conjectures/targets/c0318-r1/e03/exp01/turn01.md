```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

n = 9
def cat(k):
    return comb(2*k, k)//(k+1)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

ch = [(a,b) for a,b in combinations(range(n),2) if 1 < b-a < n-1]
bit = {p: 1 << j for j,p in enumerate(ch)}
def edge(a,b):
    return bit.get(tuple(sorted((a,b))), 0)

@cache
def triang(a,b):
    if b-a <= 2:
        return (0,)
    return tuple(edge(a,k) | edge(k,b) | l | r
                 for k in range(a+1,b)
                 for l in triang(a,k) for r in triang(k,b))

T = sorted(triang(0,n-1))
N = len(T)
assert N == len(set(T)) == cat(n-2)
assert all(x.bit_count() == n-3 for x in T)
index = {x:i for i,x in enumerate(T)}
images = []
for sign in (1,-1):
    for shift in range(n):
        perm = [edge((shift+sign*a)%n,(shift+sign*b)%n) for a,b in ch]
        images.append([index[sum(perm[j] for j in bits(x))] for x in T])
orb = [-1]*N
O = []
for i in range(N):
    if orb[i] == -1:
        o = sorted({g[i] for g in images})
        for j in o:
            orb[j] = len(O)
        O.append(o)

ear = [edge((i-1)%n,(i+1)%n) for i in range(n)]
full = (1<<n)-1
tips = [sum(1<<j for j,e in enumerate(ear) if x&e) for x in T]
with_chord = [sum(1<<i for i,x in enumerate(T) if (x>>j)&1)
              for j in range(len(ch))]
with_tip = [with_chord[e.bit_length()-1] for e in ear]
allT = (1<<N)-1
adj = []
for x in T:
    blocked = 0
    for j in bits(x):
        blocked |= with_chord[j]
    adj.append(allT ^ blocked)

columns = {}
clique_counts = Counter()
def search(left, pool, K):
    if not left:
        clique_counts[len(K)] += 1
        c = tuple(sorted(orb[i] for i in K))
        if c not in columns:
            columns[c] = K
        return
    if left.bit_count() == 1:
        return  # Every triangulation has at least two ears.
    choices = min((pool & with_tip[j] for j in bits(left)), key=int.bit_count)
    for i in bits(choices):
        assert tips[i] & left == tips[i]
        search(left ^ tips[i], pool & adj[i], K+(i,))

assert min(map(int.bit_count,tips)) >= 2
search(full, allT, ())
keys = sorted(columns)
A = np.zeros((len(O),len(keys)), dtype=int)
for j,c in enumerate(keys):
    for i in c:
        A[i,j] += 1
b = np.array([len(o) for o in O], dtype=int)
print("n, triangulations, orbit sizes:", n,N,b.tolist())
print("all labelled ear-covering disjoint cliques by size:", sorted(clique_counts.items()))
print("distinct orbit columns:",len(keys), flush=True)

As = csc_matrix(A)
cost = np.array([len(set(c))-1 for c in keys], dtype=float)
lp = linprog(cost, A_eq=As, b_eq=b, bounds=(0,None), method="highs-ds")
if lp.success:
    support = np.flatnonzero(lp.x > 1e-8)
    M = sp.Matrix(A[:,support].tolist())
    rhs = sp.Matrix(b.tolist())
    w, params = M.gauss_jordan_solve(rhs)
    assert params.rows == 0 and M*w == rhs and all(q > 0 for q in w)
    coverage = [Fraction(0)]*N
    print("certificate: weight followed by chord masks in hex; bit 0 is first in",ch)
    for j,q in zip(support,w):
        K = columns[keys[j]]
        assert all(not (T[u]&T[v]) for u,v in combinations(K,2))
        assert all(sum(bool(T[i]&e) for i in K)==1 for e in ear)
        mass = Fraction(int(q.p), int(q.q))
        for g in images:
            for i in K:
                coverage[g[i]] += mass/(2*n)
        print(str(q), *(format(T[i],"x") for i in K))
    assert set(coverage)=={Fraction(1)} and sum(w)==cat(n-3)
    print("verified exact individual coverage:",Counter(coverage))
    print("support, total mass, fixed-ear star:",len(w),sum(w),with_tip[0].bit_count())
elif lp.status == 2:
    dual = linprog(b, A_ub=-As.T, b_ub=np.zeros(len(keys)),
                   bounds=(-1,1), method="highs-ds")
    assert dual.success
    y = [Fraction(float(t)).limit_denominator(10**7) for t in dual.x]
    assert all(sum(y[i] for i in c)>=0 for c in keys)
    dot = sum(len(o)*q for o,q in zip(O,y))
    assert dot < 0
    print("exact infeasibility: (hex orbit representative, separating weight)",
          [(format(T[o[0]],"x"),str(q)) for o,q in zip(O,y)], "dot orbit sizes:",dot)
else:
    raise RuntimeError(lp.message)
```
