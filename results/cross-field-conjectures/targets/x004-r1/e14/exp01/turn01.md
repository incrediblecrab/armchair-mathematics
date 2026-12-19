```python
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from functools import lru_cache

def models():
    for p in range(1, 7):
        for q in range(1, 8-p):
            for h in range(1, min(p, q)+1):
                for outside in (0, 1):
                    yield p, q, h, outside

def examine(p, q, h, outside):
    row = tuple(range(p))
    col = tuple(range(h)) + tuple(range(p, p+q-h))
    U = frozenset(row + col)
    states = list(product(permutations(row), permutations(col)))
    index = {x:j for j,x in enumerate(states)}
    symbols = {}
    def sym(key):
        if key not in symbols:
            symbols[key] = len(symbols)
        return symbols[key]

    def payoff(state, mover, remaining):
        rem = set(remaining)
        turn = mover
        value = set()
        while True:
            x = next((x for x in state[turn] if x in rem), None)
            if x is None:
                key = ('tail', mover, turn, tuple(sorted(rem)),
                       tuple(x for x in state[0] if x in rem),
                       tuple(x for x in state[1] if x in rem))
                value.add(sym(key))
                return value
            if turn == mover:
                value.add(sym(('item', mover, x)))
            rem.remove(x)
            turn ^= 1

    adj = [[] for _ in states]
    gain_ids = {}
    forms = []
    neg = []
    def gain_pair(pos, minus):
        v = (tuple(sorted(pos)), tuple(sorted(minus)))
        if v not in gain_ids:
            a = len(forms)
            w = (v[1], v[0])
            gain_ids[v], gain_ids[w] = a, a+1
            forms.extend((v,w))
            neg.extend((a+1,a))
        return gain_ids[v]

    for a,state in enumerate(states):
        for i in (0,1):
            own, opp = state[i], state[1-i]
            for k,(x,y) in enumerate(zip(own, own[1:])):
                if x > y or min(x,y) >= h:
                    continue
                j = next(z for z,g in enumerate(opp) if g in (x,y))
                gone = set(own[:k]).union(opp[:j])
                assert not gone.intersection((x,y))
                if (outside + len(gone)) % 2 != i:
                    continue
                changed = list(state)
                changed[i] = own[:k] + (y,x) + own[k+2:]
                changed = tuple(changed)
                b = index[changed]
                pre = payoff(state, i, U-gone)
                post = payoff(changed, i, U-gone)
                if pre == post:
                    continue
                g = gain_pair(post-pre, pre-post)
                adj[a].append((b,g))
                adj[b].append((a,neg[g]))

    # G*x >= 1 is infeasible iff there is a nonzero lambda >= 0
    # with G^T*lambda = 0. First try two-term certificates.
    @lru_cache(None)
    def feasible(gs):
        if any(neg[g] in gs for g in gs):
            return False, 'opposites'
        gs = list(gs)
        while gs:
            plus = set().union(*(forms[g][0] for g in gs))
            minus = set().union(*(forms[g][1] for g in gs))
            onesided = plus ^ minus
            new = [g for g in gs if not onesided.intersection(forms[g][0]+forms[g][1])]
            if len(new) == len(gs):
                break
            gs = new
        if not gs:
            return True, 'independent-signs'
        from sympy import Matrix
        cols = sorted(set().union(*(set(forms[g][0]+forms[g][1]) for g in gs)))
        M = Matrix([[int(c in forms[g][0])-int(c in forms[g][1]) for g in gs] for c in cols])
        kernel = M.nullspace()
        if not kernel:
            return True, 'independent'
        B = Matrix.hstack(*kernel)
        # A nonempty nonnegative kernel meets sum(lambda)=1 at a vertex.
        # An extreme ray fixes dim(kernel)-1 independent coordinates to zero.
        for zeros in combinations(range(B.rows), B.cols-1):
            if not zeros:
                ray = B[:,0]
            else:
                ns = B.extract(zeros,range(B.cols)).nullspace()
                if len(ns) != 1:
                    continue
                ray = B*ns[0]
            if all(x >= 0 for x in ray) or all(x <= 0 for x in ray):
                assert M*ray == ray*0 if M.rows == ray.rows else all(x == 0 for x in M*ray)
                return False, 'larger-dependence'
        return True, 'no-positive-ray'

    stats = Counter()
    samples = []
    edge_count = sum(map(len,adj))//2
    for root in range(len(adj)):
        path, seen, gs = [root], {root}, []
        def dfs(a):
            for b,g in adj[a]:
                if b == root:
                    n = len(path)
                    # Visit both orientations, each modulo rotation. A
                    # two-edge return has only one orientation modulo rotation.
                    if n == 2 and a < root:
                        continue
                    cycle = gs+[g]
                    ok, why = feasible(tuple(sorted(set(cycle))))
                    stats[n, why] += 1
                    if ok and len(samples) < 3:
                        samples.append((n, [states[j] for j in path], why))
                elif b > root and b not in seen and len(path) < 10:
                    seen.add(b); path.append(b); gs.append(g)
                    dfs(b)
                    gs.pop(); path.pop(); seen.remove(b)
        dfs(root)
    assert sum(v for (n,_),v in stats.items() if n == 2) == edge_count
    return len(states), edge_count, stats, samples

total = Counter()
by_size = defaultdict(Counter)
baseline = Counter()
for model in models():
    p,q,h,z = model
    n,e,stats,samples = examine(*model)
    c = Counter(models=1, states=n, edges=e)
    c.update(stats)
    total.update(c)
    by_size[p+q].update(c)
    if p+q <= 6 and max(p,q) <= 4:
        baseline.update(c)
    if samples:
        print("RELAXATION SURVIVORS", model, samples, flush=True)
for s,c in sorted(by_size.items()):
    print("p+q", s, dict(c))
print("PRIOR-RANGE CROSS-CHECK", dict(baseline))
print("ALL", dict(total))
```
