```python
import itertools, math, time
from functools import lru_cache
from fractions import Fraction
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Determine the actual six-vertex optimum, not just the shell upper bound.
# Branch in descending objective order. LP proposals can only prune a node
# after an integer separating inequality has been checked.
v, m, d = 6, 15, 7
edges = list(itertools.combinations(range(v), 2))
idx = {e:i for i,e in enumerate(edges)}
P = np.array([[1 << idx[tuple(sorted((p[i],p[j])))] for i,j in edges]
              for p in itertools.permutations(range(v))], dtype=np.int64)
orb = np.full(1 << m, -1, dtype=int)
reps = []
for g in nx.graph_atlas_g():
    if len(g) != v: continue
    E = [idx[tuple(sorted(e))] for e in g.edges()]
    images = np.bitwise_or.reduce(P[:,E], axis=1, initial=0)
    assert np.all(orb[images] == -1)
    orb[images] = len(reps)
    reps.append(sum(1 << i for i in E))
assert min(orb) >= 0
size = np.bincount(orb)
n = len(reps)
layers = [[j for j,r in enumerate(reps) if r.bit_count() == k] for k in range(m+1)]
rows = []
for r in reps:
    if r.bit_count() <= d: continue
    a = np.zeros(n, dtype=np.int64)
    s = r
    while True:
        a[orb[s]] += (-1)**(r.bit_count() - s.bit_count())
        if s == 0: break
        s = (s-1) & r
    rows.append(a)
nzero = len(rows)
for J in layers:
    a = np.zeros(n, dtype=np.int64)
    a[J] = size[J]
    rows.append(a)
A = np.stack(rows)
scale = np.abs(A).max(axis=1)
H = A / scale[:,None]
soft = np.column_stack((np.vstack((H,-H)), -np.ones(2*len(A))))
cost = np.r_[np.zeros(n),1.]

@lru_cache(maxsize=60000)
def reachable(k, mask):
    if not mask: return 1
    bit = mask & -mask
    b = reachable(k, mask-bit)
    return b | (b << int(size[layers[k][bit.bit_length()-1]]))
allowed = []
for k,J in enumerate(layers):
    b = reachable(k,(1<<len(J))-1)
    allowed.append([i for i in range(math.comb(m,k)+1) if b>>i&1])

nodes = [0,1,2,3,12,13,14,15]
def ent(k,j):
    z = Fraction(math.comb(m,k),math.comb(m,j))*math.prod(
        Fraction(k-i,j-i) for i in nodes if i!=j)
    assert z.denominator == 1
    return int(z)
T = np.array([[ent(k,j) for j in nodes] for k in range(m+1)],dtype=np.int64)
profiles = np.array(list(itertools.product(*[allowed[j] for j in nodes]))) @ T.T
for k in range(m+1):
    profiles = profiles[np.isin(profiles[:,k],allowed[k])]
N = 2*(profiles @ np.arange(m+1,-m,-2))-(1<<m)
order = np.argsort(-N)
print("shell profiles above the constant:",sum(N>(1<<m)),flush=True)

def propagate(row, lo, hi):
    for k,J in enumerate(layers):
        rem = int(row[k] - size[J] @ lo[J])
        free = sum(1<<j for j,i in enumerate(J) if lo[i]!=hi[i])
        if rem<0 or not (reachable(k,free)>>rem&1): return False
        for j,i in enumerate(J):
            if free>>j&1:
                b = reachable(k,free^(1<<j))
                if not (b>>rem&1): lo[i]=1
                if rem<size[i] or not (b>>(rem-int(size[i]))&1): hi[i]=0
    return True

start = time.monotonic()
calls = empty = knap = finished = 0
for ix in order:
    score,row = int(N[ix]), profiles[ix]
    if score <= (1<<m):
        print("EXACT optimum = 1, attained by the constant +1")
        break
    target = np.r_[np.zeros(nzero,dtype=np.int64),row]
    rhs = np.r_[target/scale, -target/scale]
    todo = [(np.zeros(n,dtype=np.int64),np.ones(n,dtype=np.int64))]
    witness = None
    while todo and time.monotonic()-start < 215 and calls<6000:
        lo,hi = todo.pop()
        if not propagate(row,lo,hi):
            knap += 1
            continue
        r = linprog(cost,A_ub=soft,b_ub=rhs,bounds=list(zip(lo,hi))+[(0,None)],
                    method="highs")
        calls += 1
        assert r.success,r.message
        if r.fun > 1e-8:
            w = r.ineqlin.marginals
            y0 = (w[:len(A)]-w[len(A):])/scale
            # For a feasible assignment, y.A.z = y.target exactly, and
            # the box gives exact coordinatewise lower and upper bounds.
            for D in (10**7,10**11,10**14):
                y = np.rint(D*y0).astype(np.int64).astype(object)
                coeff = y @ A
                t = y @ target
                mn = np.minimum(coeff*lo,coeff*hi).sum()
                mx = np.maximum(coeff*lo,coeff*hi).sum()
                if not mn <= t <= mx: break
            else: raise AssertionError(("uncertified",r.fun))
            empty += 1
            continue
        z = np.rint(r.x[:-1]).astype(np.int64)
        if np.array_equal(A@z,target) and np.all(lo<=z) and np.all(z<=hi):
            witness = z
            break
        frac = np.abs(r.x[:-1]-z)
        i = int(np.argmax(np.where(lo!=hi,frac,-1.)))
        assert lo[i]!=hi[i]
        h=hi.copy(); h[i]=0
        b=lo.copy(); b[i]=1
        todo.extend([(lo,h),(b,hi)])
    if witness is not None:
        # Independent labeled Möbius transform, and objective from truth table.
        zz = witness[orb]
        mob = zz.copy()
        for i in range(m):
            q = mob.reshape(-1,2,1<<i)
            q[:,1,:] -= q[:,0,:]
        deg = max((s.bit_count() for s in np.flatnonzero(mob).tolist()),default=0)
        exact = sum((2*int(z)-1)*(m+1-2*s.bit_count()) for s,z in enumerate(zz))
        assert deg<=d and exact==score
        print("EXACT optimum:",Fraction(score,1<<m),"degree:",deg)
        print("positive graph representatives:",[r for r,z in zip(reps,witness) if z])
        break
    if todo:
        print("incomplete at upper bound:",Fraction(score,1<<m),"pending nodes:",len(todo))
        break
    finished += 1
print("profiles excluded, LP calls, integer-certified empty leaves, knapsack prunes:",
      finished,calls,empty,knap)
```
