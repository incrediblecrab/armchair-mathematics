```python
from itertools import combinations, combinations_with_replacement, product, islice
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import ITotalizer
import numpy as np

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def graph(masks, edges=()):
    A = [(1<<((i-1)%6)) | (1<<((i+1)%6)) for i in range(6)]
    for m in masks:
        u = len(A)
        A.append(m)
        for v in bits(m):
            A[v] |= 1<<u
    for u,v in edges:
        A[u] |= 1<<v
        A[v] |= 1<<u
    return A

def paths(A,k):
    def dfs(P,available):
        if len(P)==k:
            if P[0]<P[-1]:
                yield P
            return
        u = P[-1]
        for v in bits(available & A[u]):
            yield from dfs(P+(v,), available & ~A[u] & ~(1<<v))
    for u in range(len(A)):
        yield from dfs((u,),((1<<len(A))-1) ^ (1<<u))

# All six rotation replies are reused on one C6. In addition to both
# relays and both orientations of the pincer, impose EVERY cycle-cop
# move, at EVERY subsequent state, to the greatest fixed point.
masks = [m for m in range(64) if next(paths(graph([m]),6),None) is None]
n = 6+len(masks)
A0 = graph(masks)
cn = [[i,(i-1)%6,(i+1)%6] for i in range(6)]
top = 0
def var():
    global top
    top += 1
    return top

sel = {i:var() for i in range(6,n)}
E = {ij:var() for ij in combinations(sel,2)}
exact = var()
clauses = []
possible = set()
for (i,j),e in E.items():
    clauses += [[-e,sel[i]],[-e,sel[j]]]
    for b in (0,1):
        H = graph([masks[i-6],masks[j-6]],[(6,7)] if b else [])
        if next(paths(H,6),None) is not None:
            clauses.append([-sel[i],-sel[j],-e if b else e])
        elif b:
            possible.add((i,j))
# Only mask 0 is not already connected to the cycle. In any connected
# realization its representative can be chosen on a boundary edge.
zero = masks.index(0)+6
clauses.append([-sel[zero]]+[E[tuple(sorted((zero,i)))] for i in sel if i!=zero])

rows = list(combinations_with_replacement(range(6),3))
idx = {c:i for i,c in enumerate(rows)}
W = {}
for d,C in enumerate(rows):
    cover = 0
    for c in C:
        cover |= A0[c] | (1<<c)
    for u in range(n):
        if not (cover>>u)&1:
            W[d,u] = var()
            if u>=6:
                clauses.append([-W[d,u],sel[u]])
R = {}
for d in range(len(rows)):
    for u in range(n):
        R[d,u] = var()
        ans = []
        for v in range(n):
            w = W.get((d,v))
            if w is None:
                continue
            if u==v or (A0[u]>>v)&1:
                ans.append(w)
            elif min(u,v)>=6:
                ij = tuple(sorted((u,v)))
                if ij in possible:
                    z = var()
                    clauses += [[-z,w],[-exact,-z,E[ij]]]
                    ans.append(z)
        clauses.append([-R[d,u]]+ans)
for i,C in enumerate(rows):
    ds = {idx[tuple(sorted(d))] for d in product(*(cn[c] for c in C))}
    for u in range(n):
        if (i,u) in W:
            clauses.extend([[-W[i,u],R[d,u]] for d in ds])
for j in range(6):
    C = tuple(sorted((a-j)%6 for a in (1,2,3)))
    clauses.append([W[idx[C],(5-j)%6]])

T = ITotalizer(lits=list(sel.values()), ubound=len(sel)-1, top_id=top)
S = Solver(name="g4", bootstrap_with=clauses+T.cnf.clauses)
cuts = set()
start = monotonic()
def run(b,concrete,deadline):
    assumptions = [exact if concrete else -exact]
    if b<len(sel):
        assumptions.append(-T.rhs[b])
    models = 0
    while monotonic()<deadline:
        timer = Timer(max(.01,deadline-monotonic()),S.interrupt)
        timer.start()
        try:
            ok = S.solve_limited(assumptions=assumptions,expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            S.clear_interrupt()
        if ok is not True:
            return ("UNSAT" if ok is False else "timeout"),models,None
        models += 1
        pos = set(S.get_model())
        chosen = [i for i in sel if sel[i] in pos]
        H = graph([masks[i-6] for i in chosen],
                  [(6+a,6+b) for a,b in combinations(range(len(chosen)),2)
                   if E[chosen[a],chosen[b]] in pos])
        bad = list(islice(paths(H,6),400))
        if not bad:
            return "SAT",models,H
        for P in bad:
            vs = sorted(chosen[u-6] for u in P if u>=6)
            clause = [-sel[u] for u in vs]
            for ij in combinations(vs,2):
                e = E[ij]
                clause.append(-e if e in pos else e)
            t = tuple(clause)
            if t not in cuts:
                cuts.add(t)
                S.add_clause(clause)
    return "timeout",models,None

# Independent exact game: reduce one cop coordinate at a time; the
# three successive intersections equal the simultaneous-move test.
def game(A,k,nc):
    N = [a|(1<<i) for i,a in enumerate(A)]
    U = (1<<len(A))-1
    dims = (nc,)*k
    W = np.full(dims,U,dtype=np.uint64)
    for axis in range(k):
        sh = [1]*k
        sh[axis] = nc
        W &= np.array([U^m for m in N[:nc]],dtype=np.uint64).reshape(sh)
    reps = tuple(zip(*combinations_with_replacement(range(nc),k)))
    history = []
    while True:
        roots = None if k!=3 else sum(
            bool(int(W[tuple((a-j)%6 for a in (1,2,3))]) & (1<<((5-j)%6)))
            for j in range(6))
        history.append((int(np.count_nonzero(W[reps])),roots))
        vals,inv = np.unique(W,return_inverse=True)
        reach = []
        for w in vals:
            m = 0
            for u in bits(int(w)):
                m |= N[u]
            reach.append(m)
        Z = np.array(reach,dtype=np.uint64)[inv].reshape(dims)
        for axis in range(k):
            Z = np.stack([np.bitwise_and.reduce(
                np.take(Z,list(bits(N[i]&((1<<nc)-1))),axis=axis),axis=axis)
                for i in range(nc)],axis=axis)
        Z &= W
        if np.array_equal(Z,W):
            return history
        W = Z

print("single-vertex types",len(sel),"compatible adjacent type pairs",len(possible),
      "closed-rotation obligations: six stable roots",flush=True)
saved = {}
for concrete,seconds in [(True,140),(False,90)]:
    if not concrete and True in saved:
        break
    end = monotonic()+seconds
    for b in [5,6,7,8,9,10,len(sel)]:
        deadline = end if b==len(sel) else min(end,monotonic()+13)
        status,models,H = run(b,concrete,deadline)
        print("actual representative edges" if concrete else "possible mask edges",
              "bound",b,status,"models",models,"cumulative path cuts",len(cuts),flush=True)
        if H is not None:
            saved[concrete] = H
            print("earlier-neighbor masks beyond cycle",
                  [H[i]&((1<<i)-1) for i in range(6,len(H))],
                  "induced P5,P6",*[sum(1 for _ in paths(H,k)) for k in (5,6)],flush=True)
            print("cycle-only cops: (nonempty rows, surviving rotation roots)",
                  game(H,3,6),flush=True)
            if len(H)<=35:
                for k in (1,2,3):
                    print("unrestricted",k,game(H,k,len(H)),flush=True)
            break
        if monotonic()>=end:
            break
S.delete()
T.delete()
```
