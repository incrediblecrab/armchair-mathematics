```python
from functools import lru_cache
from collections import Counter
from random import Random
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Minicard

def bits(m):
    while m:
        h = m & -m
        yield h
        m -= h

def nonempty(m):
    a = m
    while a:
        yield a
        a = (a-1) & m

def run(seed, seconds):
    # First profile. Use a root schedule invariant under swaps within each
    # pair and permutations within ten triples. Symmetry is an extra SAT
    # ansatz, not a necessary consequence of a minimum-support packing.
    sizes = [1]*4 + [2]*10 + [3]*12
    W, off = [], 0
    for s in sizes:
        W.append(((1 << s)-1) << off)
        off += s
    S, P, T = W[:4], W[4:14], W[14:]
    rng = Random(seed)
    perm = P[:]
    rng.shuffle(perm)
    permT = T[:]
    rng.shuffle(permT)
    loss = {}
    for q in range(10):
        for i in bits(P[q]):
            loss[i] = ({S[q]} if q < 3 else
                       set(permT[2*(q-3):2*(q-3)+2]) if q < 9 else
                       {S[0], S[1]})
    for q in range(10):
        for i in bits(T[q]):
            loss[i] = {perm[q]}
    for i in bits(T[10]):
        loss[i] = {S[3]}
    for i,b in zip(bits(T[11]), [S[2], S[2], S[3]]):
        loss[i] = {b}
    assert len(loss) == 56 and all(
        sum(b in targets for targets in loss.values()) == 5-b.bit_count()
        for b in W)
    groups = W[:-1] + [sum(list(bits(T[-1]))[:2]), list(bits(T[-1]))[-1]]
    @lru_cache(None)
    def canon(z):
        ans = 0
        for g in groups:
            ans |= (g & -g) * ((1 << (z & g).bit_count())-1)
        return ans

    ids, pinned, clauses = {}, {}, []
    top = 0
    def fresh():
        nonlocal top
        top += 1
        return top
    def color(z):
        z = canon(z)
        if z not in ids:
            ids[z] = fresh()
        return ids[z]
    def pin(z,c):
        h = color(z)
        if h in pinned and pinned[h] != c:
            raise ValueError(("root pin clash",z))
        pinned[h] = c
    def state(z,V):
        pin(z,0)
        for b in V:
            for a in nonempty(b):
                pin(z^a, int(a == b))
            for n in range(60):
                color(z^b^(1 << n))
    def swapblocks(V,d,k,b):
        return [((d^k) if c == d else (k|b) if c == b else c) for c in V]

    state(0,W)
    for i,targets in loss.items():
        for b in W:
            if i & b:
                continue
            pin(i^b, int(b not in targets))
            for a in nonempty(b):
                color(i^a)
                if b in targets:
                    pin(i^a,0)
    # Representatives of all six first exchanges; relabeling block indices
    # after repair is immaterial.
    first = []
    for q in range(3):
        i = P[q] & -P[q]
        V = swapblocks(W,P[q],i,S[q])
        state(i,V)
        first.append((i,V))
    for z,V in first:
        for d in V:
            if d.bit_count() < 2:
                continue
            ys = set()
            for k in bits(d):
                y = z^k
                if canon(y) in ys:
                    continue
                ys.add(canon(y))
                L = {}
                for b in V:
                    if b == d:
                        continue
                    L[b] = fresh()
                    hits = list({color(y^a) for a in nonempty(b)})
                    clauses.extend([[-L[b],-h] for h in hits])
                    clauses.append([L[b]] + hits)
                clauses.append(list(L.values()))
                for b,l in L.items():
                    others = [m for c,m in L.items() if c != b]
                    if b.bit_count() >= d.bit_count():
                        clauses.append(others)
                    elif d.bit_count() == 2:
                        u = fresh()
                        clauses.append([u]+others)
                        clauses.extend([[-u,-m] for m in others])
                        for c in swapblocks(V,d,k,b):
                            for a in nonempty(c):
                                h = color(y^a)
                                clauses.append([-u, h if a == c else -h])
    adj = {}
    for z,h in ids.items():
        nbs = [ids[w] for n in range(60) if (w := canon(z^(1<<n))) in ids]
        if len(nbs)>5:
            adj[h] = Counter(nbs)
    # Exact unary propagation on the induced-degree bounds, counting orbit
    # multiplicities, not just distinct neighbor representatives.
    while True:
        before = len(pinned)
        for a,nb in adj.items():
            cap = [5,5]
            for h,m in nb.items():
                if h in pinned:
                    cap[1-pinned[h]] -= m
            allowed = [c for c in (0,1) if cap[c]>=0 and pinned.get(a,c)==c]
            if not allowed:
                return ("degree propagation contradiction",len(ids),len(pinned))
            if len(allowed)==1:
                c, = allowed
                pinned[a] = c
                for h,m in nb.items():
                    if h not in pinned and m > cap[c]:
                        pinned[h] = c
        if before==len(pinned):
            break
    edges = {}
    tic = monotonic()
    with Minicard() as solver:
        for h,c in pinned.items():
            solver.add_clause([h if c else -h])
        for cl in clauses:
            if any(abs(h) in pinned and pinned[abs(h)]==(h>0) for h in cl):
                continue
            solver.add_clause([h for h in cl if abs(h) not in pinned])
        for a,nb in adj.items():
            cost, free = 0,[]
            for h,m in nb.items():
                if a in pinned and h in pinned:
                    cost += m*(pinned[a]!=pinned[h])
                elif a in pinned:
                    free += [(-h if pinned[a] else h)]*m
                elif h in pinned:
                    free += [(-a if pinned[h] else a)]*m
                else:
                    key = (min(a,h),max(a,h))
                    if key not in edges:
                        x = edges[key] = fresh()
                        for cl in ([a,h,-x],[-a,-h,-x],[a,-h,x],[-a,h,x]):
                            solver.add_clause(cl)
                    free += [edges[key]]*m
            if len(free)>5-cost:
                solver.add_atmost(free,5-cost)
        timer = Timer(seconds,solver.interrupt)
        timer.start()
        try:
            ok = solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        info = (len(ids),len(pinned),len(edges),solver.accum_stats()['conflicts'],
                round(monotonic()-tic,2))
        if ok is not True:
            return ("orbit schedule UNSAT" if ok is False else "cutoff",info)
        true = {h for h in solver.get_model() if h>0}
        assert all((h in true)==c for h,c in pinned.items())
        assert all(any((abs(h) in true)==(h>0) for h in cl) for cl in clauses)
        peak = max(sum(m for h,m in ns.items() if (h in true)!=(a in true))
                   for a,ns in adj.items())
        assert peak<=5
        digest = sha256(b''.join(z.to_bytes(8,'little')+bytes([h in true])
                                  for z,h in sorted(ids.items()))).hexdigest()
        return ("verified two-step orbit coloring",info,peak,digest)

for seed in (0,1,2,3):
    print(seed,run(seed,48),flush=True)
```
