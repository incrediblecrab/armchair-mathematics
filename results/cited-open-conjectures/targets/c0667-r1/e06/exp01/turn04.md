```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import networkx as nx
import numpy as np
from math import sqrt
from fractions import Fraction

# Independent exact check of every small-order rooted limb, including the
# small h where the three-edge bucket inequality leaves cases unresolved.
B = 1 << 50
B2 = B*B

def rooting(adj, a):
    order = [a]
    index = {a: 0}
    par = [-1]
    for v in order:
        for u in adj[v]:
            if u not in index:
                index[u] = len(order)
                order.append(u)
                par.append(index[v])
    children = [[] for _ in par]
    for i in range(len(par)-1, 0, -1):
        children[par[i]].append(tuple(sorted(children[i])))
    return par, tuple(sorted(children[0]))

def top(par, guess, doubled):
    # The symmetric quotient adds a leaf of squared weight 2 at vertex 0.
    # Eliminate that leaf last, alongside the root of the limb.
    def above(X):
        if X <= 0:
            return False
        f = [X]*len(par)
        g = [1]*len(par)
        for i in range(len(par)-1, 0, -1):
            if f[i] <= 0:
                return False
            j = par[i]
            f[j] = f[j]*f[i] - B2*g[j]*g[i]
            g[j] *= f[i]
        return X*f[0] > 2*B2*g[0] if doubled else f[0] > 0
    x = int(guess*B)
    step = 2
    while above(x-step) or not above(x+step):
        step *= 2
    l, u = x-step, x+step
    while u-l > 1:
        m = (l+u)//2
        if above(m): u = m
        else: l = m
    return l, u

def matrix(adj):
    A = np.zeros((len(adj)+1, len(adj)+1))
    for i, row in enumerate(adj):
        for j in row:
            A[i,j] = 1
    return A

def folded_top(A, a, par):
    A[-1,a] = A[a,-1] = sqrt(2)
    guess = np.linalg.eigvalsh(A)[-1]
    A[-1,a] = A[a,-1] = 0
    return top(par, guess, True)

def comet_table(h):
    table = {}
    for k in range(h):
        d = h-1-k
        adj = [[] for _ in range(h)]
        for i in range(1,h):
            j = i-1 if i<=d else 0
            adj[i].append(j)
            adj[j].append(i)
        par, sig = rooting(adj,d)
        if sig in table:
            table[sig][2].append(k)
            continue
        A = matrix(adj)
        l,u = top(par,np.linalg.eigvalsh(A[:-1,:-1])[-1],False)
        L,U = folded_top(A,d,par)
        table[sig] = (L-u,U-l,[k])
    return table

grand_total = grand_losses = 0
best_across = None
for h in range(1,17):
    comets = comet_table(h)
    gl = min(x[0] for x in comets.values())
    gu = min(x[1] for x in comets.values())
    winners = [ks for l,u,ks in comets.values() if l<=gu]
    count = losses = 0
    best_l = best_u = sample = None
    trees = [nx.empty_graph(1)] if h==1 else nx.nonisomorphic_trees(h)
    for H in trees:
        adj = [list(H[i]) for i in range(h)]
        A = matrix(adj)
        l,u = top(rooting(adj,0)[0],np.linalg.eigvalsh(A[:-1,:-1])[-1],False)
        seen = set()
        for a in range(h):
            par,sig = rooting(adj,a)
            if sig in seen: continue
            seen.add(sig)
            count += 1
            if sig in comets: continue
            L,U = folded_top(A,a,par)
            lower,upper = L-u,U-l
            if lower<=gu:
                raise RuntimeError(("not a proven strict loss",h,par,(l,u),(L,U),(gl,gu)))
            losses += 1
            if best_l is None or lower<best_l: best_l=lower
            if best_u is None or upper<best_u:
                best_u = upper
                sample = (par,(l,u),(L,U))
    assert count-losses == len(comets)
    grand_total += count
    grand_losses += losses
    ratio = None if not losses else (10**6*best_l//gu, -(-10**6*best_u//gl))
    print("h, rooted, non-comet losses, winning k, min non-comet ratio x10^6:",
          h,count,losses,winners,ratio,flush=True)
    if losses and (best_across is None or Fraction(best_u,gl)<best_across[0]):
        best_across = (Fraction(best_u,gl),h,sample,(gl,gu),ratio)
    if h in (15,16):
        print("  closest witness (root 0 parents, 2^50 limb and folded intervals),"
              " 2^50 comet gap interval:",sample,(gl,gu),flush=True)
print("Totals through h=16: rooted, non-comet strict losses:",grand_total,grand_losses)
print("Closest sampled across h<=16: h, witness, 2^50 comparator interval, ratio x10^6:",
      best_across[1:])
```
