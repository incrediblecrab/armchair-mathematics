```python
from collections import Counter, deque
from fractions import Fraction
from functools import cache
from math import lcm
import random

M, X, FULL = 12, 11, 4095
ID = tuple(range(M))
cases = {1: (1, 93, 117, 176), 3: (118, 125, 164, 176, 195, 228, 255),
         5: (94, 109, 115, 213, 234)}
rng = random.Random(31512)
ps, seen = [], set()
while len(ps) < 256:
    p = tuple(rng.sample(range(11), 11))
    if p not in seen:
        seen.add(p)
        ps.append(p)

@cache
def adj(r):
    return tuple(r[:c]+(r[c+1], r[c])+r[c+2:] for c in range(M-1))

@cache
def alloc(a, b):
    # Independent RR implementation: remove the highest remaining item at each turn.
    rem, own = FULL, 0
    for i in range(M):
        r = (a, b)[i % 2]
        g = next(g for g in r if (rem >> g) & 1)
        rem ^= 1 << g
        if not i % 2:
            own |= 1 << g
    return own

@cache
def feasible(rows):
    # w=1+z. Dictionary for nonnegative slacks: s=A*z+sum(A)-b.
    n = M-1
    D = [[sum(a)-b, *a] for a, b in sorted(rows)]
    basic, nonbasic = list(range(n, n+len(D))), list(range(n))
    while True:
        r = min((i for i, t in enumerate(D) if t[0] < 0),
                key=basic.__getitem__, default=None)
        if r is None:
            w = [Fraction(1)]*n
            for var, t in zip(basic, D):
                if var < n:
                    w[var] += t[0]
            assert min(w) >= 1 and all(sum(x*y for x,y in zip(a,w)) >= b for a,b in rows)
            return tuple(w)
        j = min((j for j in range(n) if D[r][1+j] > 0),
                key=nonbasic.__getitem__, default=None)
        if j is None:
            return None
        h = j+1
        inv = Fraction(1) / D[r][h]
        p = [-x*inv for x in D[r]]
        p[h] = inv
        for i,t in enumerate(D):
            if i != r and t[h]:
                f, t[h] = t[h], 0
                D[i] = [x+f*y for x,y in zip(t,p)]
        D[r] = p
        basic[r], nonbasic[j] = nonbasic[j], basic[r]

def test(k, s):
    p = ps[s]
    truth = (ID, p[:k-1]+(X,)+p[k-1:])
    @cache
    def tops(i, bundle):
        z, out = 0, []
        for g in truth[i][:-1]:
            z += (bundle >> g) & 1
            out.append(z)
        return tuple(out)

    @cache
    def menu(st, i):
        a,b = st
        if i == 0:
            return tuple(alloc(t,b) for t in (a, *adj(a)))
        return tuple(FULL ^ alloc(a,t) for t in (b, *adj(b)))

    def step(st,i,c):
        st = list(st)
        st[i] = adj(st[i])[c-1]
        return tuple(st)

    def diff(a,b):
        return tuple(x-y for x,y in zip(a,b))

    @cache
    def info(st,i,c):
        masks = menu(st,i)
        old, new = tops(i,masks[0]), tops(i,masks[c])
        gain = diff(new,old)
        rows = {(gain,1)}
        dom = []
        for j,mask in enumerate(masks):
            d = diff(new,tops(i,mask))
            if max(d) <= 0 and min(d) < 0:
                dom.append(j)
            if min(d) < 0:
                rows.add((d,0))
        return gain, tuple(dom), frozenset(rows)

    states, reached = [truth], {truth}
    edges, reverse, tails = {}, {}, set()
    for st in states:
        row = []
        for i in range(2):
            masks = menu(st,i)
            for c in range(1,M):
                if masks[0] == masks[c]:
                    continue
                nxt = step(st,i,c)
                if nxt[1].index(X) not in (k-1,k):
                    continue
                gain,dom,rows = info(st,i,c)
                if max(gain) <= 0:
                    continue
                assert nxt[0][-1] == X
                up = nxt[1].index(X) < st[1].index(X)
                row.append((nxt,i,c,up))
                if up:
                    tails.add(st)
                else:
                    reverse.setdefault(nxt,[]).append(st)
                if nxt not in reached:
                    reached.add(nxt)
                    states.append(nxt)
        edges[st] = row

    corridor = set(tails)
    q = deque(tails)
    while q:
        for st in reverse.get(q.popleft(),()):
            if st not in corridor:
                corridor.add(st)
                q.append(st)
    assert truth in corridor

    def search(mode):
        # sd: remove edges strictly dominated by a single cut, no common utility imposed.
        # gain: only fixed-utility strict gains throughout.
        # last_free: all but the upward move must also be full-menu best responses.
        empty = frozenset()
        q = deque([(truth,empty,empty,())])
        seen = {(truth,empty,empty)}
        while q:
            st,A,B,path = q.popleft()
            for nxt,i,c,up in edges[st]:
                if not up and nxt not in corridor:
                    continue
                gain,dom,bestrows = info(st,i,c)
                if mode == "sd" and dom:
                    continue
                a,b = A,B
                if mode != "sd":
                    rows = bestrows if mode == "last_free" and not up else {(gain,1)}
                    if mode == "last_free" and not up and dom:
                        continue
                    u = (A,B)[i] | rows
                    if feasible(u) is None:
                        continue
                    a,b = (u,B) if i == 0 else (A,u)
                path2 = path+((i+1,c),)
                if up:
                    return path2,(a,b)
                key = (nxt,a,b)
                if key not in seen:
                    seen.add(key)
                    q.append((*key,path2))
        return None

    modes = ("sd","gain","last_free")
    out = {m:search(m) for m in modes}
    up_edges = [(st,i,c) for st in tails for _,i,c,up in edges[st] if up]
    n_up_dom = sum(bool(info(st,i,c)[1]) for st,i,c in up_edges)
    n_up_best = sum(feasible(info(st,i,c)[2]) is not None for st,i,c in up_edges)
    stats = tuple(0 if out[m] is None else len(out[m][0]) for m in modes)
    print("k/sample; up, up dominated, up locally best; shortest SD/gain/last_free (0=none):",
          k,s,len(up_edges),n_up_dom,n_up_best,stats)
    replays = []
    for mode in ("last_free","gain"):
        if not out[mode]:
            continue
        path,systems = out[mode]
        utils = []
        for i,rows in enumerate(systems):
            w = feasible(rows)
            scale = lcm(*(x.denominator for x in w))
            by_item = [0]*M
            for j,g in enumerate(truth[i]):
                by_item[g] = int(sum(w[j:])*scale)
            utils.append(tuple(by_item))
        st = truth
        replay = []
        for j,(agent,cut) in enumerate(path):
            i = agent-1
            scores = tuple(sum(utils[i][g] for g in ID if (mask>>g)&1)
                           for mask in menu(st,i))
            assert scores[cut] > scores[0]
            if mode == "last_free" and j < len(path)-1:
                assert scores[cut] == max(scores)
            dom = info(st,i,cut)[1]
            st = step(st,i,cut)
            replay.append((agent,cut,st[1].index(X)+1,dom,scores))
        replays.append((mode,len(path),k,s,truth[1],tuple(utils),tuple(replay)))
    return stats,(len(up_edges),n_up_dom,n_up_best),replays

total, bywindow, witnesses = Counter(), {}, []
for k,samples in cases.items():
    counts = [0]*6
    for s in samples:
        lengths,n,w = test(k,s)
        for j in range(3):
            counts[j] += int(lengths[j] > 0)
            counts[3+j] += n[j]
        witnesses.extend(w)
    bywindow[k] = counts
print("window totals: cases SD/gain/last_free; edges up/dominated/individually best",bywindow)
for mode in ("last_free","gain"):
    sel = [w for w in witnesses if w[0] == mode]
    if sel:
        mode,length,k,s,truth,utils,replay = min(sel)
        print("shortest",mode,"k/sample/truth2/utils by item",k,s,truth,utils)
        print("agent, cut, x slot after, strictly dominating cuts, payoffs [stay,cuts 1..11]")
        for line in replay:
            print(*line)
```
