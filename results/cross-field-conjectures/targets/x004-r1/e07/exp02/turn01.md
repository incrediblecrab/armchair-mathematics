```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from random import Random

def swap(r, k):
    return r[:k] + (r[k+1], r[k]) + r[k+2:]

def move(R, i, k):
    return (R[0], swap(R[1], k)) if i else (swap(R[0], k), R[1])

@lru_cache(maxsize=65536)
def rr(R):
    used = first = 0
    p = [0, 0]
    for t in range(len(R[0])):
        i = t % 2
        while used & (1 << R[i][p[i]]):
            p[i] += 1
        b = 1 << R[i][p[i]]
        used |= b
        if not i:
            first |= b
    return first

def topmasks(r):
    s, out = 0, []
    for a in r[:-1]:
        s |= 1 << a
        out.append(s)
    return tuple(out)

def gaprow(A, B, i, tops):
    if i:
        A, B = B, A  # Complement bundles reverse the difference.
    return tuple((A & s).bit_count() - (B & s).bit_count() for s in tops[i])

def rename_mask(a, x, y):
    return a ^ ((1 << x) | (1 << y)) if ((a >> x) ^ (a >> y)) & 1 else a

def harder(A, B, i, tops, xy):
    a = gaprow(A, B, i, tops)
    if xy is None:
        return a
    b = gaprow(rename_mask(A, *xy), rename_mask(B, *xy), i, tops)
    assert all(v <= w for v, w in zip(a, b)) or all(w <= v for v, w in zip(a, b))
    return min(a, b)  # Componentwise smaller, independently of the positive gaps.

def exact_gaps(rows, d):
    # Solve a.g >= b, g >= 1. Dictionary variables are g-1 and nonnegative
    # slacks. Zero objective is dual-feasible; use Bland's dual simplex rule.
    strongest = {}
    for a, b in rows:
        strongest[a] = max(b, strongest.get(a, b))
    rows = list(strongest.items())
    T = [[F(sum(a)-b)] + list(map(F, a)) for a, b in rows]
    basic, nonbasic = list(range(d, d+len(T))), list(range(d))
    while True:
        bad = [k for k, row in enumerate(T) if row[0] < 0]
        if not bad:
            g = [F(1)] * d
            for var, row in zip(basic, T):
                if var < d:
                    g[var] += row[0]
            assert all(z >= 1 for z in g)
            assert all(sum(x*y for x,y in zip(a,g)) >= b for a,b in rows)
            return g
        k = min(bad, key=basic.__getitem__)
        cols = [j for j in range(d) if T[k][j+1] > 0]
        if not cols:
            return None
        e = min(cols, key=nonbasic.__getitem__)
        j, old = e+1, T[k]
        piv = old[j]
        new = [-z/piv for z in old]
        new[j] = 1/piv
        for h, row in enumerate(T):
            if h != k and row[j]:
                c = row[j]
                row[j] = F(0)
                T[h] = [u+c*v for u,v in zip(row,new)]
        T[k] = new
        basic[k], nonbasic[e] = nonbasic[e], basic[k]

def solve_path(truth, prefix, half, xy, full):
    m = len(truth[0])
    tops = tuple(map(topmasks, truth))
    rows = [[], []]
    R = truth
    for step, (i,k) in enumerate(prefix+half):
        pair = None if step < len(prefix) else xy
        S = move(R,i,k)
        A = rr(S)
        rows[i].append((harder(A,rr(R),i,tops,pair),1))
        if full:
            for j in range(m-1):
                if j != k:
                    rows[i].append((harder(A,rr(move(R,i,j)),i,tops,pair),0))
        R = S
    gs = [exact_gaps(row,m-1) for row in rows]
    return None if None in gs else gs

def replay(truth, prefix, half, xy, gs):
    m = len(truth[0])
    v = []
    for r,g in zip(truth,gs):
        val = [F(0)]*m
        for j in reversed(range(m-1)):
            val[r[j]] = val[r[j+1]] + g[j]
        v.append(val)
    R = truth
    root = truth if not prefix else None
    trace = []
    for t,(i,k) in enumerate(prefix+half+half):
        def payoff(S):
            mask = rr(S) ^ (((1<<m)-1) if i else 0)
            return sum(v[i][j] for j in range(m) if mask & (1<<j))
        scores = [payoff(R)] + [payoff(move(R,i,j)) for j in range(m-1)]
        assert scores[k+1] == max(scores) and scores[k+1] > scores[0]
        trace.append(tuple(map(str,scores)))
        R = move(R,i,k)
        if t+1 == len(prefix):
            root = R
        if t+1 == len(prefix)+len(half):
            x,y = xy
            assert R == tuple(tuple(y if z==x else x if z==y else z for z in r) for r in root)
    assert root == R
    print("CERTIFICATE (items, agents, cuts zero-based):",
          "truth",truth,"item values",[list(map(str,w)) for w in v],
          "prefix",prefix,"half",half,"transposition",xy,"payoffs [stay,cuts...]",trace,flush=True)

def test_pair(truth, prefix, R, xy, distances, st):
    m = len(R[0])
    x,y = xy
    bits = (1<<x)|(1<<y)
    tops = tuple(map(topmasks,truth))
    target = tuple(tuple(y if z==x else x if z==y else z for z in r) for r in R)
    pos = tuple({v:k for k,v in enumerate(r)} for r in target)
    length = sum(2*d-1 for d in distances)
    # Counts of all shortest paths, then with three increasingly strong
    # edge filters. An adjacent inversion of the target reduces distance by 1.
    layer = {R:[1,1,1,1]}
    parents = defaultdict(list)
    deepest = [0,0,0,0]
    for h in range(1,length+1):
        nxt = {}
        for S,ns in layer.items():
            B = rr(S)
            for i,r in enumerate(S):
                for k in range(m-1):
                    if pos[i][r[k]] < pos[i][r[k+1]]:
                        continue
                    Q = move(S,i,k)
                    A = rr(Q)
                    diff = A ^ B
                    ns2 = nxt.setdefault(Q,[0,0,0,0])
                    ns2[0] += ns[0]
                    if not diff:
                        continue
                    ns2[1] += ns[1]
                    if not diff & ~bits:  # D + sigma D = 0
                        continue
                    ns2[2] += ns[2]
                    if ns[3] and max(harder(A,B,i,tops,xy)) > 0:
                        ns2[3] += ns[3]
                        parents[Q].append((S,(i,k)))
        layer = nxt
        for j in range(4):
            if any(ns[j] for ns in layer.values()):
                deepest[j] = h
    assert list(layer) == [target]
    counts = layer[target]
    assert counts[0] == (80 if length==6 else 672)
    st["pairs"] += 1
    for label,n in zip(("raw","all_changed","noncancel","edgewise_gain"),counts):
        st[label] += n
    for j,key in ((1,"changed"),(2,"noncancel"),(3,"edgegain")):
        st["max_depth_"+key] = max(deepest[j],st["max_depth_"+key])
    def backtrack(Q, rev):
        if Q != R:
            for S,step in parents[Q]:
                backtrack(S,rev+(step,))
            return
        half = rev[::-1]
        if solve_path(truth,prefix,half,xy,False) is None:
            return
        st["joint_strict"] += 1
        gs = solve_path(truth,prefix,half,xy,True)
        if gs is not None:
            st["joint_BR"] += 1
            replay(truth,prefix,half,xy,gs)
            raise SystemExit
    if counts[3]:
        backtrack(target,())

def sample(m):
    rng = Random(3151500+m)
    identity = tuple(range(m))
    stats = defaultdict(Counter)
    roots = set()
    for t in range(512):
        while True:
            truth = (identity,tuple(rng.sample(identity,m)))
            prefix, R = (), truth
            if t % 2:
                tops = tuple(map(topmasks,truth))
                opts = []
                for i in range(2):
                    gain = [sum(gaprow(rr(move(truth,i,k)),rr(truth),i,tops)) for k in range(m-1)]
                    best = max(gain)
                    if best>0:
                        opts.extend((i,k) for k,a in enumerate(gain) if a==best)
                if not opts:
                    continue
                step = rng.choice(opts)
                prefix, R = (step,), move(truth,*step)
            if R not in roots:
                roots.add(R)
                break
        for x in range(m):
            for y in range(x+1,m):
                ds = tuple(abs(r.index(x)-r.index(y)) for r in R)
                kind = tuple(sorted(ds))
                if kind in ((2,2),(2,3)):
                    test_pair(truth,prefix,R,(x,y),ds,stats[len(prefix),kind])
    print("m",m,"roots",len(roots),"seed",3151500+m,flush=True)
    for key,st in sorted(stats.items()):
        print("prefix length, distances:",key,dict(sorted(st.items())),
              "joint_strict",st["joint_strict"],"joint_BR",st["joint_BR"],flush=True)

assert exact_gaps([((1,-1),1),((-1,1),1)],2) is None
assert exact_gaps([((1,-1),0),((-1,1),0)],2) == [1,1]
for m in (12,14):
    sample(m)
```
