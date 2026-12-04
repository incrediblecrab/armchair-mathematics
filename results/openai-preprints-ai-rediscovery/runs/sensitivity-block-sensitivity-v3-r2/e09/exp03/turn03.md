```python
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver
import numpy as np
import sympy as sp

# A candidate endpoint-local failure: OR of three four-bit packets.
# Each packet accepts at exactly 0011 and 1100. Use all six pair blocks.
n = 12
V = range(1 << n)
bits = [1 << i for i in range(n)]
blocks = [b << (4*j) for j in range(3) for b in (3,12)]
f = [any((x >> (4*j) & 15) in (3,12) for j in range(3)) for x in V]
def nb(x):
    return [x ^ b for b in bits]
deg = [sum(f[y] != f[x] for y in nb(x)) for x in V]
R = sorted({y for B in blocks for y in nb(B) if not f[y]})
assert all(deg[y] == 1 for y in R)
C = sorted({z for y in R for z in nb(y) if f[z]})
A = sp.Matrix([[int((y ^ z).bit_count() == 1) for z in C] for y in R])
assert sorted(C) == sorted(blocks) and A.T*A == 4*sp.eye(6)
print("packet example: s0,s1,number of local rows, local norm squared:",
      max(d for x,d in enumerate(deg) if not f[x]),
      max(d for x,d in enumerate(deg) if f[x]), len(R), 4, flush=True)

# Search all additional minimal packing types first occurring in dimension six.
# For a LOCAL failure we require global s < m; for an unrestricted failure
# this condition is automatic. A "cut" freezes an exact forbidden subgraph.
def search(n, blocks, local, seconds):
    V = range(1 << n)
    m = len(blocks)
    nb = [{x ^ (1 << i) for i in range(n)} for x in V]
    zone = set.union(*(nb[b] for b in blocks)) if local else set(V)
    def lit(x,a):
        return x+1 if a else -x-1
    group = []
    for p in permutations(range(n)):
        g = [sum(1 << p[i] for i in range(n) if x >> i & 1) for x in V]
        if {g[b] for b in blocks} == set(blocks):
            group.append(g)

    # Work componentwise, using exact Bareiss elimination, on the smaller side.
    def forbidden(A):
        if not A.size:
            return False
        if A.shape[0] > A.shape[1]:
            A = A.T
        M = A @ A.T
        if np.max(M.sum(axis=1), initial=0) < m:
            return False
        unseen = set(range(len(M)))
        while unseen:
            cc = [unseen.pop()]
            for i in cc:
                add = set(np.flatnonzero(M[i])) & unseen
                cc.extend(add)
                unseen -= add
            H = M[np.ix_(cc,cc)]
            if max(H.sum(axis=1)) < m:
                continue
            K = (m*np.eye(len(cc),dtype=int)-H).tolist()
            prev = 1
            for i in range(len(K)):
                d = K[i][i]
                if d <= 0:
                    return True
                for j in range(i+1,len(K)):
                    for k in range(i+1,len(K)):
                        K[j][k] = (d*K[j][k]-K[j][i]*K[i][k])//prev
                prev = d
        return False

    with Solver(name='g4') as sat:
        for B in blocks:
            sat.add_clause([lit(B,1)])
            t = (B-1)&B
            while True:
                sat.add_clause([lit(t,0)])
                if not t: break
                t = (t-1)&B
        for x in V:
            for S in combinations(nb[x],m):
                for a in (0,1):
                    sat.add_clause([lit(x,1-a)]+[lit(y,a) for y in S])
        start = monotonic()
        it = 0
        while monotonic()-start < seconds:
            if not sat.solve(): return ("exhausted",it)
            it += 1
            ones = {v-1 for v in sat.get_model() if v>0}
            R,C = sorted(zone-ones),sorted(ones)
            A = np.array([[int(y in nb[x]) for y in C] for x in R],dtype=int)
            if not forbidden(A):
                M = sp.Matrix(A @ A.T)
                K = m*sp.eye(len(R))-M
                w = K.inv()*sp.ones(len(R),1)
                assert all(t>0 for t in w) and K*w == sp.ones(len(R),1)
                return ("strict obstruction",it,hex(sum(1<<x for x in ones)),R,list(w))
            r,c = list(range(len(R))),list(range(len(C)))
            for T,U,rows in [(r,c,True),(c,r,False)]:
                for i in T.copy():
                    S = [j for j in T if j!=i]
                    if forbidden(A[np.ix_(S,U) if rows else np.ix_(U,S)]):
                        T.remove(i)
            assert forbidden(A[np.ix_(r,c)])
            for g in group:
                sat.add_clause([lit(g[R[i]],1) for i in r]+[lit(g[C[j]],0) for j in c])
        return ("timeout",it)

for B in [(3,12,48),(1,2,4,56),(1,2,12,48),(1,2,4,8,48)]:
    result = search(6,B,True,35)
    print("six-bit endpoint-local", B,result,flush=True)
    if result[0] != "exhausted":
        print("six-bit unrestricted", B,search(6,B,False,30),flush=True)
```
