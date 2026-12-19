```python
from itertools import combinations, permutations
from collections import Counter
from random import Random
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

blue = [[(a-b) % 8 not in (3, 4, 5) for b in range(8)] for a in range(8)]

def longest(w, tables=False):
    n = len(w)
    col = [1]*n
    best = 1
    if tables:
        L = [[0]*n for _ in w]
        R = [[0]*n for _ in w]
    for i in reversed(range(n)):
        row = 1
        b = blue[w[i]]
        for j in range(i+1, n):
            if b[w[j]]:
                l, r = 1+col[j], 1+row
                if tables:
                    L[i][j], R[i][j] = l, r
                if l > best: best = l
                if r > col[j]: col[j] = r
                if l > row: row = l
    return (best, L, R) if tables else best

def run(m, seconds):
    end = monotonic() + seconds
    counts = [1 if a in (0,3,6) else m for a in range(8)]
    letters = [a for a in range(8) for _ in range(counts[a])]
    n, ell = len(letters), 2*m+2
    copies = [[i for i,a in enumerate(letters) if a == b] for b in range(8)]
    rng = Random(40013+m)

    # Exact baseline, modulo the colour-preserving reflection a -> 6-a.
    hist = Counter()
    best, bw = n+1, None
    for p in permutations(range(8)):
        if p.index(0) > p.index(6): continue
        w = [a for a in p for _ in range(counts[a])]
        d = longest(w)
        hist[d] += 1
        if d < best: best, bw = d, w
    print("m", m, "block-order histogram (one per reflection pair)", sorted(hist.items()),
          "best", ''.join(map(str,bw)), flush=True)
    if best < ell: return bw

    s = Solver(name='g4')
    nv = 1
    T = 1
    s.add_clause([T])
    def new():
        nonlocal nv
        nv += 1
        return nv
    def add(c):
        if T not in c:
            s.add_clause([v for v in c if v != -T])
    def one(xs):
        add(xs)
        for x,y in combinations(xs,2): add([-x,-y])

    lt = [[-T]*n for _ in letters]
    for i,j in combinations(range(n),2):
        v = T if letters[i] == letters[j] else new()
        lt[i][j], lt[j][i] = v, -v
    for i,j,k in combinations(range(n),3):
        add([-lt[i][j],-lt[j][k],lt[i][k]])
        add([lt[i][j],lt[j][k],-lt[i][k]])
    add([lt[copies[0][0]][copies[6][0]]])

    pathrank = [v for i in range(ell//2) for v in (i,ell-1-i)]
    q = ell-1
    cliques = []
    for mask in range(1,256):
        A = [a for a in range(8) if mask >> a & 1]
        if all(blue[a][b] for a,b in combinations(A,2)):
            wt = sum(counts[a] for a in A)
            assert wt <= q
            if wt == q: cliques.append(A)

    for A in cliques:
        Q = [y for a in A for y in copies[a]]
        # slot[t][y]: y is the t-th vertex of this clique, zero-based.
        slot = [{} for _ in Q]
        for a in A:
            for h,y in enumerate(copies[a]):
                ys = []
                for t in range(h, q-counts[a]+h+1):
                    slot[t][y] = new()
                    ys.append(slot[t][y])
                one(ys)
        for st in slot: one(list(st.values()))
        for x in range(n):
            gap = [T]+[new() for _ in Q]+[-T]
            for t,st in enumerate(slot):
                add([-gap[t+1],gap[t]])
                for y,v in st.items():
                    add([-v,-gap[t+1],lt[y][x]])
                    add([-v,gap[t+1],-lt[y][x]])
            if letters[x] in A: continue
            for k in range(q+1):
                h = pathrank.index(k)
                near = pathrank[max(0,h-1):h]+pathrank[h+1:h+2]
                ts = [u-(u>k) for u in near]
                red_slots = [v for t in ts for y,v in slot[t].items()
                             if not blue[letters[x]][letters[y]]]
                add([-gap[k],gap[k+1]]+red_slots)

    print("m",m,"tight cliques",cliques,"clique-plus-one tests",len(cliques)*(n-q),
          "initial variables/clauses",nv,s.nof_clauses(),flush=True)

    def forbid_pattern(dom):
        # Exclude EVERY subsequence with these allowed letters at each rank.
        # reach[y] means a pattern prefix can end at occurrence y.
        prev = {y:T for y in range(n) if letters[y] in dom[0]}
        for h in range(1,ell):
            cur = {}
            for y in range(n):
                if letters[y] not in dom[h]: continue
                v = -T if h == ell-1 else new()
                cur[y] = v
                for x,u in prev.items():
                    if lt[x][y] != -T: add([-u,-lt[x][y],v])
            prev = cur

    seen = set()
    models = 0
    while monotonic() < end:
        timer = Timer(max(0.01,end-monotonic()),s.interrupt)
        timer.start()
        try:
            ok = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ok is not True:
            print("m",m,"EXCLUDED" if ok is False else "TIME LIMIT",
                  "models",models,"witness patterns",len(seen),"best",best,
                  ''.join(map(str,bw)),s.accum_stats(),flush=True)
            s.delete()
            return
        model = set(s.get_model())
        vs = sorted(range(n),key=lambda j:sum(lt[i][j] in model for i in range(n)))
        w = [letters[v] for v in vs]
        assert all(lt[i][j] in model for i,j in combinations(vs,2))
        d,L,R = longest(w,True)
        models += 1
        if d < best: best,bw = d,w
        if d < ell:
            assert not any(all(not blue[w[x]][w[y]] for x,y in combinations(t,2))
                           for t in combinations(range(n),3))
            print("HIT",m,"word",''.join(map(str,w)),"maximum left-starting",d,flush=True)
            s.delete()
            return w
        starts = [(i,j) for i,j in combinations(range(n),2) if L[i][j]>=ell]
        added = 0
        for _ in range(32):
            i,j = rng.choice(starts)
            sel = [i,j]
            left = True
            for need in range(ell-1,1,-1):
                if left:
                    i = rng.choice([h for h in range(i+1,j) if R[h][j]>=need])
                    sel.append(i)
                else:
                    j = rng.choice([h for h in range(i+1,j) if L[i][h]>=need])
                    sel.append(j)
                left = not left
            assert all(blue[w[x]][w[y]] for x,y in zip(sel,sel[1:]))
            dom = [{w[x]} for x in sorted(sel)]
            inds = list(range(ell))
            rng.shuffle(inds)
            for h in inds:
                t = pathrank.index(h)
                nb = pathrank[max(0,t-1):t]+pathrank[t+1:t+2]
                dom[h] = {a for a in range(8) if
                          all(blue[a][b] for z in nb for b in dom[z])}
            assert all(all(blue[a][b] for a in dom[x] for b in dom[y])
                       for x,y in zip(pathrank,pathrank[1:]))
            key = tuple(tuple(sorted(z)) for z in dom)
            if key not in seen:
                seen.add(key)
                forbid_pattern(dom)
                added += 1
                if added == 4: break
        assert added
        if models == 1 or models % 25 == 0:
            print("m",m,"models",models,"best",best,"patterns",len(seen),flush=True)
    print("m",m,"TIME LIMIT","models",models,"patterns",len(seen),"best",best,
          ''.join(map(str,bw)),flush=True)
    s.delete()

for m,seconds in [(6,100),(7,85),(8,85)]:
    if run(m,seconds) is not None: break
```
