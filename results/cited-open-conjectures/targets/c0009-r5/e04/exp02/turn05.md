```python
from itertools import combinations, permutations
from collections import deque
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Test the same thinning hypothesis for every relabeling of every seed in
# the two exhausted components. It suffices to test their maximal seeds.
n = 21
pairs = list(combinations(range(n), 2))
m = len(pairs)
E = np.zeros((n,n), dtype=np.int16)
for e,(i,j) in enumerate(pairs,1):
    E[i,j] = E[j,i] = e
S = np.array(list(combinations(range(n),7)), dtype=np.int16)
Q = np.array(list(combinations(range(n),4)), dtype=np.int16)
p = np.array([0,6,1,5,2,4,3])
P = np.concatenate([E[S[:,o[:-1]],S[:,o[1:]]] for o in (p,6-p)])
K = np.stack([E[Q[:,i],Q[:,j]] for i,j in combinations(range(4),2)],axis=1)
J = np.stack([E[S[:,i],S[:,j]] for i,j in combinations(range(7),2)],axis=1)
seeds = [
    '000000110111001111110000000100011111111110101011111010011010111111001111011011111100111101100011111010011111111001111010100011101111100011101110111110100100011101110011101110111011100101101100101100001100000000',
    '000000001111111111110001111001000011111001111001111101101000001111111111111111001111101101000110111111011001101111110110110111111011110111111011000000101110111101001111101001000101100010110010110101100000100000'
]
U = frozenset(range(1,m+1))

def vector(b):
    B = np.zeros(m+1,dtype=bool)
    B[list(b)] = True
    return B

def minimal(b,rows):
    B = vector(b)
    sel = B[rows]
    cnt = sel.sum(axis=1)
    assert cnt.min() >= 1
    f = frozenset(map(int,rows[sel & (cnt==1)[:,None]]))
    use = ~vector(f)[rows].any(axis=1)
    if not use.any():
        yield f
        return
    opts = np.sort(np.where(sel[use],rows[use],0),axis=1)
    cs = [tuple(map(int,r[r!=0])) for r in np.unique(opts,axis=0)]
    with Solver(name='g4',bootstrap_with=cs) as sol:
        while sol.solve():
            pick = {v for v in sol.get_model() if v>0}
            for e in sorted(pick):
                pick.remove(e)
                if any(pick.isdisjoint(c) for c in cs):
                    pick.add(e)
            sol.add_clause([-e for e in pick])
            yield f | pick

parents = []
for ci,text in enumerate(seeds,1):
    b = frozenset(e for e,c in enumerate(text,1) if c=='1')
    lows = set(minimal(b,P))
    highs = set()
    queue = deque(lows)
    while queue:
        lo = queue.popleft()
        for r in minimal(U-lo,K):
            hi = U-r
            if hi not in highs:
                highs.add(hi)
                for x in minimal(hi,P):
                    if x not in lows:
                        lows.add(x)
                        queue.append(x)
    print("component",ci,"minimal/maximal:",len(lows),len(highs),flush=True)
    parents.extend((ci,h) for h in sorted(highs,key=lambda h:tuple(sorted(h))))

# Necessary density bound in EVERY order: remove each right endpoint's
# leftmost red edge; next remove each left endpoint's rightmost red edge;
# alternate for five rounds. A surviving edge extends backwards through
# the five rounds to a red alternating 7-path, since each restored endpoint
# lies strictly outside the current pair. Each round discards one extreme
# vertex from the interval supporting surviving edges. Thus at most
# 20+19+18+17+16=90 red edges and at least 120 blue edges are necessary.
#
# Necessary degree cap: in a cycle-free final coloring list the blue
# neighbors of v clockwise from v. An increasing blue two-edge path
# among them closes a blue boundary quadrangle through v. Hence sources
# and nonsources are two red cliques, each of size <=6; degree(v)<=12.
start = monotonic()
for num,(ci,hi) in enumerate(parents,1):
    deadline = monotonic() + max(0,260-(monotonic()-start))/(len(parents)-num+1)
    ids = sorted(hi)
    B = vector(hi)
    print("parent",num,"component",ci,"blue",len(hi),"lex bits",
          ''.join(str(int(x)) for x in B[1:]),flush=True)

    # Round LP dual weights, then certify the upper bound by integer
    # arithmetic only. For each kept edge ij pay w_i+w_j from degree
    # budgets and top it up to 2 if needed using the parent edge.
    M = np.zeros((n,len(ids)),dtype=int)
    for col,e in enumerate(ids):
        i,j = pairs[e-1]
        M[i,col] = M[j,col] = 1
    lp = linprog(-np.ones(len(ids)),A_ub=M,b_ub=np.full(n,12),bounds=(0,1))
    assert lp.success
    w = np.maximum(0,np.rint(-2*lp.ineqlin.marginals).astype(int))
    cap2 = int(12*w.sum()+np.maximum(0,2-w@M).sum())
    print("degree certificate: 2|F| <=",cap2,"weights",w.tolist(),flush=True)
    if cap2 < 240:
        print("EXCLUDED in all orders by density and degree alone",flush=True)
        continue

    pool = IDPool(start_from=m+1)
    cnf = [[-e] for e in U-hi]
    def atmost(lits,k):
        if len(lits)>k:
            cnf.extend(CardEnc.atmost(lits=lits,bound=k,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    atmost([-e for e in ids],len(ids)-120)
    # A cycle-free graph admits an orientation with each blue triangle
    # cyclic: direct i<j backwards if it has an interior common blue
    # neighbor, forwards if exterior. Both types at once form a forbidden
    # quadrangle. Every in- and out-neighborhood is therefore a red clique.
    D = {}
    for e in ids:
        i,j = pairs[e-1]
        x,y = D[i,j],D[j,i] = pool.id(),pool.id()
        cnf.extend([[-e,x,y],[-x,e],[-y,e],[-x,-y]])
    for i in range(n):
        atmost([x for (u,v),x in D.items() if u==i],6)
        atmost([x for (u,v),x in D.items() if v==i],6)
    for i,j,k in combinations(range(n),3):
        if B[E[i,j]] and B[E[i,k]] and B[E[j,k]]:
            for a,b,c in [(i,j,k),(j,k,i),(k,i,j)]:
                cnf.append([-D[a,b],-D[a,c],-int(E[b,c])])
    sj = B[J]
    use = sj.sum(axis=1) <= len(ids)-120
    cnf.extend([list(c) for c in {tuple(map(int,r[r!=0])) for r in
                np.where(sj[use],J[use],0)}])
    def solve_until(sol,end):
        while monotonic()<end:
            sol.conf_budget(1500)
            res = sol.solve_limited()
            if res is not None:
                return res
        return None

    with Solver(name='cadical195',bootstrap_with=cnf) as sol:
        res = solve_until(sol,min(deadline,monotonic()+15))
        print("order-free density/triangle/clique relaxation:",res,flush=True)
        if res is False:
            print("EXCLUDED in all orders by the relaxation",flush=True)
            continue

        O = {}
        for i,j in pairs:
            O[i,j] = pool.id()
            O[j,i] = -O[i,j]
        for i,j,k in combinations(range(n),3):
            sol.add_clause([-O[i,j],-O[j,k],O[i,k]])
            sol.add_clause([O[i,j],O[j,k],-O[i,k]])
        for q in combinations(range(n),4):
            for a,b,c,d in permutations(q):
                es = [int(E[a,b]),int(E[b,c]),int(E[c,d]),int(E[d,a])]
                if all(e in hi for e in es):
                    sol.add_clause([-e for e in es]+[-O[a,b],-O[b,c],-O[c,d]])

        tested = 0
        while True:
            res = solve_until(sol,deadline)
            if res is not True:
                print("full order search:",res,"orders/models checked:",tested,flush=True)
                break
            model = set(sol.get_model())
            order = np.array(sorted(range(n),key=lambda j:
                sum(O[i,j] in model for i in range(n) if i!=j)))
            F = vector(hi & model)
            T = order[S]
            tested += 1
            added = 0
            for o in (p,6-p):
                pp = E[T[:,o[:-1]],T[:,o[1:]]]
                bad = np.flatnonzero(~F[pp].any(axis=1))
                for r in bad[::max(1,(len(bad)+399)//400)]:
                    a = T[r]
                    sol.add_clause(pp[r].tolist()+[-O[i,j] for i,j in zip(a,a[1:])])
                    added += 1
            if not added:
                blue = {ij for ij in pairs if F[E[order[ij[0]],order[ij[1]]]]}
                red = [0,0]
                for s in combinations(range(n),7):
                    for h,o in enumerate(((0,6,1,5,2,4,3),(6,0,5,1,4,2,3))):
                        a = tuple(s[t] for t in o)
                        red[h] += all((min(i,j),max(i,j)) not in blue for i,j in zip(a,a[1:]))
                cyc = sum(all(ij in blue for ij in ((a,b),(b,c),(c,d),(a,d)))
                          for a,b,c,d in combinations(range(n),4))
                assert red == [0,0] and cyc == 0
                print("COUNTEREXAMPLE independent counts:",red,cyc,"lex bits:",
                      ''.join(str(int(ij in blue)) for ij in pairs),flush=True)
                raise SystemExit
print("finished in",round(monotonic()-start,1),"seconds")
```
