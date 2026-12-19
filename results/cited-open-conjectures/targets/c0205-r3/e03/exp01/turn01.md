```python
from collections import Counter, defaultdict
from itertools import combinations
from random import Random
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def transpose(R, n):
    C = [0] * n
    for i, r in enumerate(R):
        for j in bits(r):
            C[j] |= 1 << i
    return C

def matching_at_least(rows, cols, k):
    if k <= 0:
        return True
    if len(rows) < k or cols.bit_count() < k:
        return False
    mate = {}
    def aug(i, seen):
        avail = rows[i] & cols
        for j in bits(avail):
            if j in seen:
                continue
            seen.add(j)
            if j not in mate or aug(mate[j], seen):
                mate[j] = i
                return True
        return False
    size = 0
    for i in range(len(rows)):
        if aug(i, set()):
            size += 1
            if size == k:
                return True
    return False

def base(n, seed, mode):
    g = Random(100000*n + 1000*mode + seed)
    F = (1 << n) - 1
    R, C = [F]*n, [F]*n
    edges = [(i,j) for i in range(n) for j in range(n)]
    g.shuffle(edges)
    if mode == 1:
        hr = g.randint(4, min(n-4, n//2+1))
        hc = g.randint(4, min(n-4, n//2+1))
        edges.sort(key=lambda e: int((e[0] < hr) != (e[1] < hc)))
    elif mode == 2:
        # Protect a sparse template until last; greedily repair it if
        # it was not expanding. Every unprotected edge is still tested.
        h = 4 if seed % 3 or n < 13 else 5
        l = n-h
        P = list(range(l))
        g.shuffle(P)
        keep = {(h+i,h+P[i]) for i in range(l)}
        for rev in range(2):
            order = list(range(h))
            g.shuffle(order)
            lows = list(range(l))
            g.shuffle(lows)
            for t,i in enumerate(lows):
                if seed % 4:
                    nbr = [order[(3*t+j) % h] for j in range(3)]
                else:
                    nbr = g.sample(range(h),3)
                for j in nbr:
                    keep.add((j,h+i) if rev else (h+i,j))
        edges.sort(key=keep.__contains__)
    for x,y in edges:
        dx,dy = R[x].bit_count(),C[y].bit_count()
        if min(dx,dy) == 4:
            continue
        # A newly empty rectangle must contain row x and column y.
        # A cover avoiding x,y must take their other neighbors and
        # then cover the residual bipartite graph (Konig's theorem).
        need = n+3-(dx+dy-2)
        if need <= 0 or matching_at_least(
                [R[i] for i in bits(F ^ C[y])], F ^ R[x], need):
            R[x] ^= 1 << y
            C[y] ^= 1 << x
    return R,C

pc_cache = {}
def rectangles(R,C):
    n = len(R)
    F = (1 << n)-1
    if n not in pc_cache:
        pc_cache[n] = np.fromiter((i.bit_count() for i in range(F+1)),
                                  dtype=np.int16, count=F+1)
    pc = pc_cache[n]
    U = np.zeros(F+1,dtype=np.int32)
    for i,r in enumerate(R):
        b = 1 << i
        U[b:2*b] = U[:b] | r
    domain = (pc >= 1) & (pc <= n-3)
    surplus = pc[U]-pc
    assert np.all(surplus[domain] >= 3)
    W = {(i,j): [] for i,r in enumerate(R) for j in bits(r)}
    for z in np.flatnonzero(domain & (surplus == 3)):
        X = int(z)
        N = int(U[z])
        for j in bits(N):
            t = C[j] & X
            if t and not (t & (t-1)):
                W[t.bit_length()-1,j].append((X,(F ^ N) | (1 << j)))
    assert all(W.values()), "base not edge-minimal"
    return W

def audit(R,p,emit=False):
    n = len(R)
    F = (1 << n)-1
    A = [sum(1 << j for j in range(n) if i != j and (R[i] >> p[j]) & 1)
         for i in range(n)]
    B = transpose(A,n)
    deg = [(B[i].bit_count(),A[i].bit_count()) for i in range(n)]
    dels = [sum(1 << i for i in s)
            for k in range(3) for s in combinations(range(n),k)]
    def reach(M,x,alive):
        seen = front = 1 << x
        while front:
            nxt = 0
            for i in bits(front):
                nxt |= M[i]
            front = nxt & alive & ~seen
            seen |= front
        return seen
    for S in dels:
        alive = F ^ S
        root = (alive & -alive).bit_length()-1
        assert reach(A,root,alive) == reach(B,root,alive) == alive
    arcs = [(x,y) for x,r in enumerate(A) for y in bits(r)]
    cuts = []
    for x,y in arcs:
        A[x] ^= 1 << y
        for S in dels:
            if S & ((1 << x) | (1 << y)):
                continue
            alive = F ^ S
            X = reach(A,x,alive)
            if not (X >> y) & 1:
                break
        else:
            raise AssertionError(("noncritical",x,y))
        A[x] ^= 1 << y
        Y = alive ^ X
        assert [(i,j) for i in bits(X) for j in bits(A[i] & Y)] == [(x,y)]
        cuts.append((x,y,S,X))
    if emit:
        assert (3,3) not in deg
        print("COUNTEREXAMPLE, zero-based; row masks",R,"p",p)
        print("arcs",arcs,"(in,out)",deg,"strong deletion sets",len(dels))
        print("sole-crossing cuts (tail,head,deleted mask,source-side mask)",cuts)
    return len(dels),len(cuts),deg.count((3,3))

def solve(R,C,W,control=False):
    n = len(R)
    F = (1 << n)-1
    v = lambda i,j: 1+n*i+j
    fresh = n*n
    with Solver(name='g4') as s:
        for i in range(n):
            for vs in ([v(i,j) for j in range(n)],[v(j,i) for j in range(n)]):
                s.add_clause(vs)
                for a,b in combinations(vs,2):
                    s.add_clause([-a,-b])
        hh,other = [],[]
        for x,y in W:
            dx,dy = R[x].bit_count(),C[y].bit_count()
            if dx == dy == 4 and not control:
                s.add_clause([-v(x,y)])
            (hh if min(dx,dy)>4 else other).append((x,y))
        def add_edge(x,y):
            nonlocal fresh
            choices = {v(x,y)}
            for X,Y in W[x,y]:
                if X.bit_count() == 1:
                    choices.update(v(x,j) for j in bits(F ^ Y))
                elif Y.bit_count() == 1:
                    choices.update(v(i,y) for i in bits(F ^ X))
                else:
                    fresh += 1
                    choices.add(fresh)
                    for i in bits(X):
                        for j in bits(Y):
                            s.add_clause([-fresh,-v(i,j)])
            s.add_clause(sorted(choices))
        for x,y in hh:
            add_edge(x,y)
        s.conf_budget(20000)
        if s.solve_limited() is False:
            return "UNSAT on base high-high edges",None
        for x,y in other:
            add_edge(x,y)
        s.conf_budget(60000)
        ans = s.solve_limited(assumptions=[v(i,i) for i in range(n)] if control else [])
        if ans is not True:
            return ("UNSAT full" if ans is False else "UNKNOWN"),None
        pos = set(s.get_model())
        p = [next(j for j in range(n) if v(i,j) in pos) for i in range(n)]
        return "SAT",p

# Positive control: the identity bijection uses three nonedges.
n = 10
R = [sum(1 << j for j in range(3,n))]*3 + [7 | (1 << i) for i in range(3,n)]
C = transpose(R,n)
status,p = solve(R,C,rectangles(R,C),control=True)
assert status == "SAT"
print("control (deletion sets, critical arcs, (3,3) vertices):",audit(R,p),flush=True)

start = monotonic()
stats = defaultdict(Counter)
example = {}
done = False
for seed in range(100):
    for n in range(10,17):
        for mode in range(3):
            R,C = base(n,seed,mode)
            t = stats[n,mode]
            t["bases"] += 1
            lr = [i for i in range(n) if R[i].bit_count()==4]
            lc = [j for j in range(n) if C[j].bit_count()==4]
            HR = sum(1 << i for i in range(n) if i not in lr)
            HC = sum(1 << j for j in range(n) if j not in lc)
            if matching_at_least([R[i] for i in lr],HC,4) and \
               matching_at_least([C[j] for j in lc],HR,4):
                t["pass both size-four matchings"] += 1
                W = rectangles(R,C)
                status,p = solve(R,C,W)
                t[status] += 1
                example.setdefault(status,(n,mode,seed,R,sum(map(len,W.values()))))
                if p is not None:
                    audit(R,p,emit=True)
                    done = True
            if done or monotonic()-start > 210:
                done = True
                break
        if done:
            break
    if done:
        break
print("modes: 0 uniform deletion, 1 quadrant-prioritized, 2 protected sparse template")
for key,t in sorted(stats.items()):
    print(key,dict(t))
print("first example per solver outcome: (n,mode,seed,row masks,number of tight witnesses)")
for key,val in example.items():
    print(key,val)
```
