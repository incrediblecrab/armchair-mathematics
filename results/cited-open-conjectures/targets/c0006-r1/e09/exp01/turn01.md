```python
from itertools import combinations, product, count, accumulate
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

N = 32
V = range(N)
pairs = list(combinations(V, 2))
profiles = [(4,7,7,7,7), (7,5,7,6,7), (6,7,6,7,6)]
end = monotonic() + 278

def zig(s):
    return [s[i//2] if i % 2 == 0 else s[-1-i//2] for i in range(len(s))]

def rup_check(cnf, proof, deadline):
    # Keeping deleted clauses is sound for RUP. No CDCL search in the checker.
    digest = sha256()
    checked = 0
    with Solver(name="m22") as ck:
        for c in cnf:
            if not ck.add_clause(c, no_return=False):
                return ("verified: base unit conflict", checked, digest.hexdigest())
        for line in proof:
            if line.startswith("d"):
                continue
            c = list(map(int, line.split()))
            assert c.pop() == 0
            ok, _ = ck.propagate(assumptions=[-x for x in c])
            if ok:
                return ("not RUP", checked, c[:12])
            digest.update((line.strip() + "\n").encode())
            checked += 1
            if not c or not ck.add_clause(c, no_return=False):
                return ("verified: unit conflict", checked, digest.hexdigest())
            if checked % 8192 == 0 and monotonic() > deadline:
                return ("checker time limit", checked)
    return ("no final conflict verified", checked)

def run(p, deadline):
    ids = count(2)
    T = 1
    fresh = lambda: next(ids)
    C = []
    def add(*xs):
        if T in xs:
            return
        c = tuple(dict.fromkeys(x for x in xs if x != -T))
        if not any(-x in c for x in c):
            C.append(c)

    base = [t for t, n in enumerate(p, 1) for _ in range(n)]
    dom = [{t:T} for t in base]
    borders = []
    for t, cut in enumerate(list(accumulate(p))[:-1], 1):
        window = tuple(range(cut-2, cut+2))
        high = [fresh() for _ in window]
        for i, x in zip(window, high):
            dom[i] = {t:-x, t+1:x}
        opts = []
        for hi in combinations(range(4), 2):
            s = fresh()
            vals = tuple(t + (j in hi) for j in range(4))
            opts.append((s, vals))
            for j, x in enumerate(high):
                add(-s, x if j in hi else -x)
        add(*(s for s, _ in opts))
        for (s,_), (z,_) in combinations(opts, 2):
            add(-s,-z)
        borders.append((window,opts))

    words = set()
    for opts in product(*(opts for _,opts in borders)):
        w = base.copy()
        for (window,_), (_,vals) in zip(borders,opts):
            for i,t in zip(window,vals):
                w[i] = t
        words.add(tuple(w))
    assert len(words) == 1296
    assert all(tuple(w.count(t) for t in range(1,6)) == p for w in words)

    E = [[0]*N for _ in V]
    for i,j in pairs:
        e = E[i][j] = E[j][i] = fresh()
        for a,x in dom[i].items():
            for b,y in dom[j].items():
                if a >= b:
                    add(-x,-y,-e)
                elif b-a >= 2 and (a,b) != (1,5):
                    add(-x,-y,e)

    # These are actual longest-path levels, not merely upper bounds.
    for j in V:
        for t,y in dom[j].items():
            if t == 1:
                continue
            pred = []
            for i in range(j):
                if t-1 not in dom[i]:
                    continue
                x = dom[i][t-1]
                if x == T:
                    pred.append(E[i][j])
                else:
                    z = fresh()
                    add(-z,x)
                    add(-z,E[i][j])
                    pred.append(z)
            add(-y,*pred)

    # Split the four red path edges at their common level-3 vertex.
    reach = {}
    for t in (1,3):
        for i,j in pairs:
            if t not in dom[i] or t+2 not in dom[j]:
                continue
            mids = [h for h in range(i+1,j) if t+1 in dom[h]]
            if mids:
                z = reach[t,i,j] = fresh()
                for h in mids:
                    add(-E[i][h],-E[h][j],z)
    for i,h,j in combinations(V,3):
        add(-reach.get((1,i,h),-T), -reach.get((3,h,j),-T), -E[i][j])

    # Exact AP8 shortcut: insert one outside vertex into an entire blue 7-level.
    for t in range(1,6):
        if p[t-1] != 7:
            continue
        fixed = [i for i in V if dom[i] == {t:T}]
        sides = [(w,opts) for b,(w,opts) in enumerate(borders,1) if t in (b,b+1)]
        for choice in product(*(opts for _,opts in sides)):
            clique = sorted(fixed + [i for (w,_),(_,vals) in zip(sides,choice)
                                       for i,a in zip(w,vals) if a == t])
            assert len(clique) == 7
            guards = [-s for s,_ in choice]
            for x in V:
                if x in clique:
                    continue
                path = zig(sorted(clique+[x]))
                add(*guards, *(E[a][b] for a,b in zip(path,path[1:]) if x in (a,b)))

    # tail[b][j]: six vertices in [b,j], starting at b. Shorter tails
    # alternate between starting at their right and left interval endpoints.
    tail = [[T]*N for _ in V]
    for r in range(2,7):
        nxt = [[-T]*N for _ in V]
        for d in range(r-1,N):
            for i in range(N-d):
                j = i+d
                z = nxt[i][j] = fresh()
                if r % 2 == 0:
                    skip, rest = nxt[i][j-1], tail[i+1][j]
                else:
                    skip, rest = nxt[i+1][j], tail[i][j-1]
                add(-skip,z)
                add(E[i][j],-rest,z)
        tail = nxt

    outer = {}
    for h in V:
        prev = -T
        for b in range(1,h):
            z = outer[b,h] = fresh()
            add(-prev,z)
            add(E[b-1][h],z)
            prev = z

    rounds = cuts = 0
    separated = set()
    with Solver(name="g4", bootstrap_with=C, with_proof=True) as sat:
        while monotonic() < deadline:
            sat.conf_budget(8000)
            ans = sat.solve_limited()
            if ans is None:
                continue
            if not ans:
                digest = sha256()
                for c in C:
                    digest.update((" ".join(map(str,c))+" 0\n").encode())
                print("UNSAT", p, "words", len(words), "vars", sat.nof_vars(),
                      "clauses",len(C),"rounds/cuts",(rounds,cuts),
                      "clause SHA256",digest.hexdigest(),flush=True)
                print("proof",p,rup_check(C,sat.get_proof() or [],deadline),flush=True)
                return

            pos = {v for v in sat.get_model() if v > 0}
            R = [[E[i][j] in pos for j in V] for i in V]
            blue = [[True]*N for _ in V]
            for r in range(2,7):
                B = [[False]*N for _ in V]
                for d in range(r-1,N):
                    for i in range(N-d):
                        j = i+d
                        if r % 2 == 0:
                            B[i][j] = B[i][j-1] or (not R[i][j] and blue[i+1][j])
                        else:
                            B[i][j] = B[i+1][j] or (not R[i][j] and blue[i][j-1])
                blue = B
            bad = [(b,h) for b,h in outer if not R[b][h] and blue[b][h-1]
                   and any(not R[a][h] for a in range(b))]
            if bad:
                for b,h in bad:
                    assert (b,h) not in separated
                    separated.add((b,h))
                    c = (-outer[b,h], E[b][h], -tail[b][h-1])
                    C.append(c)
                    sat.add_clause(c)
                rounds += 1
                cuts += len(bad)
                continue

            # Independent verification from ordered vertex subsets alone.
            heights = []
            for j in V:
                heights.append(1+max((heights[i] for i in range(j) if R[i][j]),default=0))
            word = tuple(next(t for t,x in dom[i].items()
                              if x == T or (abs(x) in pos) == (x > 0)) for i in V)
            assert tuple(heights) == word and word in words and max(word) == 5
            nr = sum(R[a][b] and R[b][c] and R[c][d] and R[d][e] and R[a][e]
                     for a,b,c,d,e in combinations(V,5))
            nb = sum(not (R[a][h] or R[h][b] or R[b][g] or R[g][c] or
                          R[c][f] or R[f][d] or R[d][e])
                     for a,b,c,d,e,f,g,h in combinations(V,8))
            assert nr == nb == 0
            print("WITNESS",p,"levels","".join(map(str,word)),"MC5",nr,"AP8",nb,
                  "longest blue AP",7,"bits","".join(str(int(R[i][j])) for i,j in pairs),
                  flush=True)
            return
        print("INCOMPLETE",p,"rounds/cuts",(rounds,cuts),sat.accum_stats(),flush=True)

for idx,p in enumerate(profiles):
    now = monotonic()
    run(p, now + (end-now)/(len(profiles)-idx))
```
