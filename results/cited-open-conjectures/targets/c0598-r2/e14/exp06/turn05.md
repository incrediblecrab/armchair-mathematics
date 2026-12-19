```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np
from pysat.card import CardEnc
from pysat.solvers import Solver

V = tuple(combinations(range(1,8),3))
idx = {v:i for i,v in enumerate(V)}
def mask(it):
    return sum(1 << i for i in it)
def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def reach(rows, allowed):
    s = allowed & -allowed
    while True:
        t = s
        for i in ids(s):
            t |= rows[i] & allowed
        if t == s:
            return s
        s = t

F = (1<<35)-1
M = list(map(mask,V))
D = [mask(j for j in range(35) if not (u & M[j])) for u in M]
a = idx[(1,2,3)]
A = 1<<a
E = [D[i] ^ ((F^A) if i==a else A) for i in range(35)]

# Independently enumerate all singleton-shore models by projected SAT.
# A special is a nonneighbor of a. It attaches to the main component
# exactly when one of its base neighbors other than a survives.
path_supports = set()
def extend(i,used,allowed):
    if used.bit_count()==6:
        path_supports.add(used)
        return
    for j in ids(E[i] & allowed):
        extend(j,used|(1<<j),allowed & ~E[i] & ~(1<<j))
for i in range(35):
    extend(i,1<<i,F^(1<<i))

H = []
for p in permutations((1,2,3)):
    for q in permutations((4,5,6,7)):
        f = (0,)+p+q
        H.append([1<<idx[tuple(sorted(f[t] for t in v))] for v in V])
lo = CardEnc.atleast(list(range(1,36)),bound=23,top_id=35)
sp = CardEnc.atleast([s+1 for s in ids(D[a])],bound=3,top_id=lo.nv)
reps = {}
with Solver(name="g4", bootstrap_with=lo.clauses+sp.clauses) as sol:
    sol.add_clause([a+1])
    for s in ids(D[a]):
        sol.add_clause([-(s+1)]+[v+1 for v in ids(D[s] & ~A)])
    for q in sorted(path_supports):
        sol.add_clause([-(i+1) for i in ids(q)])
    while sol.solve():
        model = set(sol.get_model())
        live = tuple(i for i in range(35) if i+1 in model)
        orbit = {sum(h[i] for i in live) for h in H}
        rep = min(orbit)
        assert rep not in reps
        reps[rep] = len(orbit)
        for q in sorted(orbit):
            sol.add_clause([-(i+1) if q>>i&1 else i+1 for i in range(35)])
print("SAT exhausted, labeled models for fixed a:",sum(reps.values()),
      "orbits:",len(reps),flush=True)

def game(G,h):
    n = len(G)
    full = (1<<n)-1
    closed = [r|(1<<i) for i,r in enumerate(G)]
    steps = [list(ids(s)) for s in closed]
    I = tuple(np.array(z) for z in zip(*combinations_with_replacement(range(n),h)))
    win = np.zeros((n,)*h,dtype=np.uint64)
    immediate = np.zeros_like(win)
    for axis in range(h):
        shape = [1]*h
        shape[axis] = n
        win |= np.array([1<<i for i in range(n)],dtype=np.uint64).reshape(shape)
        immediate |= np.array(closed,dtype=np.uint64).reshape(shape)
    counts, first = [], None
    while True:
        w = win[I]
        counts.append(sum(int(z).bit_count() for z in w))
        if first is None and np.any(w==full):
            first = len(counts)-1
        if np.all(w==full):
            break
        pre = np.zeros_like(win)
        for i,b in enumerate(closed):
            pre |= np.where((win & np.uint64(b))==b,np.uint64(1<<i),np.uint64(0))
        for axis in range(h):
            old = pre.swapaxes(0,axis)
            new = np.empty_like(old)
            for i,opts in enumerate(steps):
                new[i] = np.bitwise_or.reduce(old[opts],axis=0)
            pre = new.swapaxes(0,axis)
        nxt = immediate | pre
        assert np.all((win & nxt)==win)
        if np.array_equal(nxt,win):
            break
        win = nxt
    return first,counts,n*len(I[0])-counts[-1]

summary = Counter()
for q,weight in sorted(reps.items(),key=lambda z:(z[0].bit_count(),z[0])):
    live = tuple(ids(q))
    n = len(live)
    G = [mask(j for j,v in enumerate(live) if E[u]>>v&1) for u in live]
    full = (1<<n)-1
    assert reach(G,full)==full
    p6 = 0
    for six in combinations(range(n),6):
        s = mask(six)
        if sorted((G[i]&s).bit_count() for i in six)==[1,1,2,2,2,2]:
            p6 += reach(G,s)==s
    closed = [r|(1<<i) for i,r in enumerate(G)]
    safe = min((full & ~(closed[i]|closed[j]|closed[k])).bit_count()
               for i,j,k in combinations_with_replacement(range(n),3))
    assert p6==0 and safe>0
    games = [game(G,h) for h in (1,2,3)]
    cn = next((h for h,(t,_,_) in enumerate(games,1) if t is not None),">3")
    word = ''.join('A' if i==a else 'B' if q>>i&1 else '-' for i in range(35))
    summary[n,cn] += weight
    print(word,"orbit",weight,"n",n,"edges",sum(map(int.bit_count,G))//2,
          "P6",p6,"min_safe",safe,"c",cn,
          "first_win_turns",[g[0] for g in games],
          "W3_by_turn",games[2][1],"3-cop evasion states",games[2][2],flush=True)
print("labeled counts by (order,cop number):",sorted(summary.items()))
```
