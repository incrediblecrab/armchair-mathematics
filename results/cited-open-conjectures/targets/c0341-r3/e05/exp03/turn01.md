```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# 0..4 are cyclic rim vertices; p=5, q=6. All paths have private interiors.
p, q = 5, 6
caps = [(p,0,1), (p,1,2), (q,2,3), (q,3,4)]
edge = lambda u,v: tuple(sorted((u,v)))
edges = sorted({edge(i,(i+1)%5) for i in range(5)}
               | {edge(h,i) for h in (p,q) for i in range(5)})
fixed = {edge(u,v) for f in caps for u,v in combinations(f,2)}
free = [e for e in edges if e not in fixed]
assert len(free) == 5
N = np.array(list(product(range(1,9),repeat=5)), dtype=np.int16)

# A traversal of a hub through two spokes projects to a side of length 2.
# Thus a short odd cycle using hubs would give a short odd closed walk
# in the uncapped graph, which in turn contains a short odd cycle.
adj = {v:[] for v in range(7)}
for u,v in edges:
    adj[u].append(v); adj[v].append(u)
tests = set()
def cycles(path):
    v = path[-1]
    for w in adj[v]:
        if w == path[0] and len(path) >= 3 and path[1] < v:
            es = {edge(a,b) for a,b in zip(path,path[1:]+[w])}
            c, ix = 2*len(es & fixed), tuple(i for i,e in enumerate(free) if e in es)
            if c+len(ix) < 9 and ix:
                tests.add((c,ix))
        elif w > path[0] and w not in path:
            cycles(path+[w])
for v in adj: cycles([v])
good = np.ones(len(N), dtype=bool)
for c,ix in tests:
    length = c+N[:,list(ix)].sum(axis=1)
    good &= (length >= 9) | ((length % 2) == 0)
eligible = set(map(tuple,N[good].tolist()))
def minimal(x):
    for i,a in enumerate(x):
        if a >= 3 and x[:i]+(a-2,)+x[i+1:] in eligible:
            return False
    return True
mins = sorted((x for x in eligible if minimal(x)), key=lambda x:(sum(x),x))
print("free order",free,"eligible",len(eligible),"of",len(N),
      "same-parity minima",len(mins),flush=True)

# Exact integer terminal-mask masses first: one mask per palette color.
# Search 3-subsets at all terminals and hubs. Fix one incident disjoint pair
# up to palette permutation. Private paths are tested by endpoint overlap.
sets = [sum(1<<j for j in c) for c in combinations(range(7),3)]
ALL = (1<<len(sets))-1
def ok(a,b,L):
    r = (a & b).bit_count()
    return r <= L//2 if L%2 else 3-r <= L//2
R = {L:[sum(1<<j for j,b in enumerate(sets) if ok(a,b,L)) for a in sets]
     for L in range(1,9)}
def solve(x):
    nbr = [[] for _ in range(11)]
    def link(u,v,L):
        nbr[u].append((v,L)); nbr[v].append((u,L))
    for u,v in fixed: link(u,v,2)
    for (u,v),L in zip(free,x): link(u,v,L)
    for h,f in enumerate(caps,7):
        for v in f: link(h,v,1)
    d = [ALL]*11
    d[p],d[7] = 1<<sets.index(7),1<<sets.index(56)
    def search(d, todo):
        while todo:
            u = todo.pop()
            i = d[u].bit_length()-1
            for v,L in nbr[u]:
                t = d[v] & R[L][i]
                if not t: return None
                if t != d[v]:
                    d[v] = t
                    if t & (t-1) == 0: todo.append(v)
        vs = [v for v in range(11) if d[v] & (d[v]-1)]
        if not vs: return [sets[t.bit_length()-1] for t in d]
        v = min(vs,key=lambda v:(d[v].bit_count(),-len(nbr[v])))
        t = d[v]
        while t:
            bit = t & -t; t -= bit
            dd = d.copy(); dd[v] = bit
            ans = search(dd,[v])
            if ans is not None: return ans
        return None
    return search(d,[p,7])

def valid(z,x):
    return (len(z)==11 and all(a in sets for a in z)
            and all(ok(z[u],z[v],2) for u,v in fixed)
            and all(ok(z[u],z[v],L) for (u,v),L in zip(free,x))
            and all(not (z[h]&z[v]) for h,f in enumerate(caps,7) for v in f))

# Exact-check rational witnesses if no integral one exists.
M = np.arange(128)
P = np.array([(M>>v)&1 for v in range(7)])
E = np.vstack((np.ones(128,dtype=int),P))
rhs = np.array([7]+[3]*7)
def lp(x, with_caps):
    A,b = [],[]
    for (u,v),L in list(zip(free,x))+[(e,2) for e in fixed]:
        a = P[u]*P[v]
        A.append(a if L%2 else -a)
        b.append(L//2 if L%2 else L//2-3)
    if with_caps:
        for f in caps:
            A.append(-np.prod(1-P[list(f)],axis=0)); b.append(-3)
    A,b = np.array(A),np.array(b)
    r = linprog(np.zeros(128), A_ub=A,b_ub=b,A_eq=E,b_eq=rhs,method="highs")
    if not r.success: return ("needs exact separation",r.status)
    y = [Fraction(float(t)).limit_denominator(10**6) for t in r.x]
    D = lcm(*(t.denominator for t in y))
    s = np.array([int(t*D) for t in y],dtype=object)
    assert min(s)>=0 and all(E@s==D*rhs.astype(object)) and all(A@s<=D*b.astype(object))
    return ("exact feasible",D)

witnesses, hard = [], []
counts = Counter()
for x in mins:
    if any(valid(z,x) for z in witnesses):
        counts["integral"] += 1
        continue
    z = solve(x)
    if z is not None:
        assert valid(z,x)
        witnesses.append(z); counts["integral"] += 1
    else:
        status = (lp(x,False),lp(x,True))
        counts[str(status)] += 1; hard.append((x,status))
print("minimal-profile outcomes",dict(counts),"distinct integral witnesses used",len(witnesses))
print("nonintegral cases",hard[:30])
if witnesses: print("example minimum and terminal/hub color bitsets",mins[0],witnesses[0])
```
