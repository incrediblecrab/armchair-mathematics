```python
import itertools
import multiprocessing as mp
import time
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

def search(s, left, right, delta, cap, middles):
    clauses, nv = [], 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            clauses.append([x for x in xs if x is not False])
    def atmost(xs, k):
        nonlocal nv
        if k < len(xs):
            enc = CardEnc.atmost(xs, bound=k, top_id=nv)
            nv = max(nv, enc.nv)
            clauses.extend(enc.clauses)

    # Q[v,k] means rank(v) >= k, including the two constant boundaries.
    Q = [[True] + [var() for _ in range(s-1)] + [False]
         for _ in range(left+right)]
    def ge(v,k):
        return Q[v][min(s,max(0,k))]
    for w in Q:
        for x,y in zip(w,w[1:]):
            add(neg(y), x)
    end = {}
    for i in range(left):
        for j in range(left,left+right):
            e = end[i,j] = var()
            for u in range(s):
                add(neg(e), neg(ge(i,u)), ge(j,u+delta))
                add(ge(i,u+1), neg(ge(j,u+delta)), e)

    # Each listed set is a red clique: these constraints only speed up search.
    for k in range(1,s):
        atmost([ge(i,k) for i in range(left)], cap-k)
        atmost([neg(ge(j,k)) for j in range(left,left+right)], cap-(s-k))
    for u in range(s-delta):
        xs = [neg(ge(i,u+1)) for i in range(left)]
        xs += [ge(j,u+delta) for j in range(left,left+right)]
        constants = sum(x is True for x in xs)
        atmost([x for x in xs if type(x) is not bool], cap-constants)

    n = left+s+right
    def edge(i,j):
        if j < left or i >= left+s or left <= i < j < left+s:
            return True
        if i < left <= j < left+s:
            return ge(i,j-left+1)
        if left <= i < left+s <= j:
            return neg(ge(j-s,i-left))
        return end[i,j-s]

    # Interval DP: skip the opposite extreme, or use its edge and switch sides.
    X = {}
    def get(i,j,d,k):
        if k == 1: return True
        if k > j-i+1: return False
        return X[i,j,d,k]
    for width in range(1,n):
        for i in range(n-width):
            j = i+width
            e = edge(i,j)
            for d in (0,1):
                for k in range(2,min(cap+1,width+1)+1):
                    skip = get(i+d,j-1+d,d,k)
                    tail = get(i+1-d,j-d,1-d,k-1)
                    if k == cap+1:
                        add(neg(skip))
                        add(neg(e),neg(tail))
                        x = False
                    elif skip is True or (e is True and tail is True):
                        x = True
                    elif e is False or tail is False:
                        x = skip
                    elif skip is False and e is True:
                        x = tail
                    elif skip is False and tail is True:
                        x = e
                    else:
                        x = var()
                        add(neg(skip),x)
                        add(neg(e),neg(tail),x)
                        add(neg(x),skip,e)
                        add(neg(x),skip,tail)
                    X[i,j,d,k] = x
                    add(neg(x), get(i,j,d,k-1))

    for name in ('cadical195','cadical153','g4'):
        try:
            solver = Solver(name=name,bootstrap_with=clauses)
            break
        except:
            if name == 'g4': raise
    print("instance", (s,left,right,delta,cap), nv, len(clauses), name, flush=True)
    if s == 12:
        seed = [2+6*(i%2) for i in range(left)] + [3+6*(j%2) for j in range(right)]
        solver.set_phases([ge(v,k) if z >= k else -ge(v,k)
                           for v,z in enumerate(seed) for k in range(1,s)])
    sat = solver.solve()
    print("SAT" if sat else "UNSAT", (s,left,right,delta,cap), flush=True)
    if not sat: return
    model = set(solver.get_model())
    ranks = [sum(x in model for x in w[1:-1]) for w in Q]
    f, g = ranks[:left], ranks[left:]
    print("f =",f,"g =",g,flush=True)

    # Independent verifier on the actual, unmerged coloring.
    words = [f] + [list(range(s)) for _ in range(middles)] + [g]
    vs = [(h,k) for h,w in enumerate(words) for k in w]
    N = len(vs)
    R = np.zeros((N,N),dtype=bool)
    for i,j in itertools.combinations(range(N),2):
        h,k = vs[i]; z,l = vs[j]
        if h == z: red = True
        elif h == 0 and z == middles+1: red = k+delta <= l
        elif z != h+1: red = False
        elif h == 0 or z == middles+1: red = k > l
        else: red = k >= l if delta else k > l
        R[i,j] = red
    from functools import lru_cache
    @lru_cache(None)
    def path(i,j,d):
        if not R[i,j]: return ()
        if not d:
            return (i,) + max([(j,)] + [path(k,j,1) for k in range(i+1,j)],key=len)
        return (j,) + max([(i,)] + [path(i,k,0) for k in range(i+1,j)],key=len)
    w = max((path(i,j,d) for i,j in itertools.combinations(range(N),2)
             for d in (0,1)),key=len)
    B = np.triu(~R,1).astype(np.int64)
    cycles = int((np.linalg.matrix_power(B,middles+1)*B).sum())
    print("verified N, b, max red, blue cycle count, red witness:",
          N,middles+2,len(w),cycles,w,flush=True)
    assert len(w) <= cap and cycles == 0

ctx = mp.get_context('fork')
for args, seconds in [((8,l,12-l,0,8,1),42) for l in (6,5,4)] + [
    ((12,11,11,2,13,3),145)]:
    start = time.monotonic()
    proc = ctx.Process(target=search,args=args)
    proc.start()
    proc.join(seconds)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        print("TIMEOUT",args,flush=True)
    else:
        print("exit",proc.exitcode,"seconds",round(time.monotonic()-start,2),flush=True)
```
