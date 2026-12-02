```python
from collections import Counter, deque

def rk(x, n):
    s = 1
    while s < n:
        x ^= x >> s
        s *= 2
    return x

def orbit(x, n):
    mask = (1 << n) - 1
    y = x
    while True:
        yield y
        y = ((y << 1) & mask) | (y >> (n-1))
        if y == x:
            break

def lift(x, q, d):
    y = 0
    for j in reversed(range(q)):
        y = (y << d) | (1 if x >> j & 1 else 3)
    return y

def lower_bound_automaton(lo, n):
    # A cyclic input has all rotation ranks >= lo iff it avoids these
    # patterns, including across the seam. Each pattern is a first mismatch.
    w = format(lo ^ (lo >> 1), f"0{n}b")
    go, fail, bad = [[-1, -1]], [0], [False]
    for i, t in enumerate(format(lo, f"0{n}b")):
        if t == "0":
            continue
        v = 0
        for c in w[:i] + str(1-int(w[i])):
            b = int(c)
            if go[v][b] == -1:
                go[v][b] = len(go)
                go.append([-1, -1])
                fail.append(0)
                bad.append(False)
            v = go[v][b]
        bad[v] = True
    queue = deque()
    for b in (0, 1):
        v = go[0][b]
        if v == -1:
            go[0][b] = 0
        else:
            queue.append(v)
    while queue:
        v = queue.popleft()
        bad[v] |= bad[fail[v]]
        for b in (0, 1):
            u = go[v][b]
            if u == -1:
                go[v][b] = go[fail[v]][b]
            else:
                fail[u] = go[fail[v]][b]
                queue.append(u)
    live = [i for i in range(len(go)) if not bad[i]]
    idx = {s:i for i,s in enumerate(live)}
    m = len(live)
    return [[idx.get(go[s][b], m) for s in live] for b in (0,1)]

def check(q, d, enumerate_order):
    n = q*d
    lo = rk(lift(1 << (q-1), q, d), n)
    hi = rk(lift(0, q, d), n)
    go = lower_bound_automaton(lo, n)
    m = len(go[0])
    # Stronger labeled-language test:
    # {w: min_rotation_rank(w)>=lo and rk(w)<=hi} == {A,B}^q.
    # First inclusion: search for ANY qualifying w violating the template.
    # k encodes previous parity, still tight to hi, mismatch seen.
    # can[i][k][v] is a bitset of achievable final automaton states.
    # A closed walk enforces the lower bound across the seam, regardless of
    # the proposed alignment. After n symbols the suffix determines the state.
    can, opts = [None]*(n+1), [None]*n
    can[n] = [[(1 << v) if k & 1 else 0 for v in range(m)] + [0]
              for k in range(8)]
    for i in reversed(range(n)):
        h = (hi >> (n-1-i)) & 1
        j = i % d
        opts[i], can[i] = [], []
        for k in range(8):
            p, tight, wrong = k >> 2, (k >> 1) & 1, k & 1
            choices = []
            row = [0]*(m+1)
            for b in (0,1):
                u = p ^ b
                if tight and u > h:
                    continue
                mismatch = (j < d-2 and b == 1) or (j == d-1 and b == 0)
                nk = 4*u + 2*(tight and u == h) + (wrong or mismatch)
                choices.append((b,nk))
                nxt = can[i+1][nk]
                for v, dest in enumerate(go[b]):
                    row[v] |= nxt[dest]
            opts[i].append(choices)
            can[i].append(row)
    bad_starts = [s for s in range(m) if (can[0][2][s] >> s) & 1]
    assert not bad_starts, ("possible non-tiled word", q, d, bad_starts)

    # Converse, independently: extrema over ALL words of each block phase.
    # Every optional position is free, so the greedy rank digit is attainable.
    def phase_extreme(phase, maximize):
        p = t = 0
        for i in range(n):
            j = (phase+i) % d
            b = (int(maximize) ^ p) if j == d-2 else int(j == d-1)
            p ^= b
            t = 2*t+p
        return t
    assert min(phase_extreme(j, False) for j in range(d)) == lo
    assert phase_extreme(0, True) == hi
    if not enumerate_order:
        print("language equality", (q,d,n), "labeled words", 1 << q)
        return Counter()

    # Start with mismatch flag already set: enumerate the unrestricted
    # qualifying language, WITHOUT requiring a tiled word during generation.
    labeled = set()
    for s in range(m):
        bit = 1 << s
        if not (can[0][3][s] & bit):
            continue
        stack = [(0,3,s,0)]
        while stack:
            i,k,v,w = stack.pop()
            if i == n:
                assert v == s and w not in labeled
                labeled.add(w)
                continue
            for b,nk in opts[i][k]:
                dest = go[b][v]
                if can[i+1][nk][dest] & bit:
                    stack.append((i+1,nk,dest,2*w+b))
    assert len(labeled) == 1 << q
    firsts = []
    while labeled:
        w = labeled.pop()
        rot = list(orbit(w,n))
        labeled.difference_update(rot)
        firsts.append(min((rk(v,n),v) for v in rot))
    firsts.sort()

    base, seen = [], set()
    for x in range(1,1 << q):
        if x not in seen:
            rot = list(orbit(x,q))
            seen.update(rot)
            r,w = min((rk(v,q),v) for v in rot)
            z = (w >> 1) | ((w & 1) << (q-1))
            assert rk(z,q) == max(rk(v,q) for v in rot) == (1 << q)-1-r//2
            base.append((r,w,z))
    base.sort()
    base.append((0,0,0))
    assert [v for _,v in firsts] == [lift(z,q,d) for _,_,z in base]

    def metrics(x,y,length):
        return (x^y).bit_count(), min((x^v).bit_count() for v in orbit(y,length))
    def root(x,length):
        p = sum(1 for _ in orbit(x,length))
        return p, (x & ((1 << p)-1)).bit_count()

    misses = Counter()
    examples = []
    for i, ((a,x),(b,y)) in enumerate(zip(firsts,firsts[1:])):
        u,v = base[i][1],base[i+1][1]
        delta = metrics(x,y,n)
        assert delta == metrics(u,v,q)
        P,W = root(x,n)
        p,w = root(u,q)
        assert (P,W) == (d*p,2*p-w)
        if delta != (1,1):
            misses[(P < n and W%2 == 1,*delta)] += 1
            examples.append((a,b,format(x,f"0{n}b"),format(y,f"0{n}b"),P,W,delta))
    print("full order", (q,d,n), "firsts",len(firsts),"misses (exempt,display,graph)",dict(misses))
    if (q,d) in {(13,3),(10,4)}:
        print("exact miss (a,b,x,y,root length,root weight,distances)", examples[0])
    return Counter(pairs=len(firsts)-1,misses=sum(misses.values()),
                   nonexempt=sum(c for (e,_,_),c in misses.items() if not e))

small = {(q,n//q) for n in (39,40) for q in range(2,n//3+1) if n%q == 0}
small |= {(16,3),(15,5),(8,23)}
large = {(39,4),(40,4),(47,3),(53,3),(60,3),(97,3),(17,17),(2,97)}
total = Counter()
for q,d in sorted(small | large):
    total.update(check(q,d,(q,d) in small))
print("full-order totals",dict(total))
```
