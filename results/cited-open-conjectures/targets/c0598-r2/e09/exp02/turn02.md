```python
from itertools import product, combinations, combinations_with_replacement
from threading import Timer
from hashlib import sha256
from time import monotonic
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def verify_rup(base, proof):
    # Deletions can be ignored: every retained lemma must itself be certified.
    added = 0
    with Minisat22(bootstrap_with=base) as checker:
        for i, line in enumerate(proof):
            if line.startswith("d"):
                continue
            lits = list(map(int, line.split()))
            assert lits.pop() == 0
            ok, _ = checker.propagate(assumptions=[-x for x in lits])
            if ok:
                return ("not RUP", i, lits)
            checker.add_clause(lits)
            added += 1
        ok, _ = checker.propagate()
        return ("verified contradiction" if not ok else "missing contradiction", added)

def game(S, N):
    n = len(S)
    full = (1 << n) - 1
    moves = [[j for j,v in enumerate(S) if N[u] & (1 << v)] for u in S]
    closed = [sum(1 << j for j in js) for js in moves]
    a = np.array(closed, dtype=np.uint64)
    safe = np.uint64(full) ^ (a[:,None,None] | a[None,:,None] | a[None,None,:])
    U = tuple(np.array(list(combinations_with_replacement(range(n), 3))).T)
    tables = []
    for h in range(0,n,8):
        tab = [0]*256
        for z in range(1,256):
            j = h + (z & -z).bit_length() - 1
            tab[z] = tab[z & (z-1)] | (closed[j] if j < n else 0)
        tables.append(np.array(tab,dtype=np.uint64))
    W = safe
    hist = []
    while True:
        q = W[U]
        hist.append((sum(int(x).bit_count() for x in q),int(np.count_nonzero(q))))
        reply = np.zeros_like(W)
        for i,tab in enumerate(tables):
            reply |= tab[(W >> (8*i)) & 255]
        for axis in range(3):
            old = np.moveaxis(reply,axis,0)
            new = np.empty_like(old)
            for i,js in enumerate(moves):
                new[i] = np.bitwise_and.reduce(old[js],axis=0)
            reply = np.moveaxis(new,0,axis)
        nxt = safe & reply
        assert np.all((W & nxt) == nxt)
        if np.array_equal(nxt,W):
            h = np.flatnonzero(q == 0)
            opening = tuple(S[int(u[h[0]])] for u in U) if len(h) else None
            return hist,opening
        W = nxt

def experiment(dims):
    words = list(product(*(range(d) for d in dims)))
    n = len(words)
    F = (1 << n) - 1
    A = [sum(1 << j for j,v in enumerate(words) if all(x!=y for x,y in zip(u,v))) for u in words]
    N = [a | (1 << i) for i,a in enumerate(A)]
    paths = []
    def extend(p,allowed):
        for v in bits(A[p[-1]] & allowed):
            if len(p) == 5:
                if p[0] < v:
                    paths.append(tuple(-i-1 for i in (*p,v)))
            else:
                extend((*p,v),allowed & ~N[p[-1]])
    for i in range(n):
        extend((i,),F)
    triangles = []
    core = paths.copy()
    for i,j,k in combinations(range(n),3):
        t = (-i-1,-j-1,-k-1)
        core.append(t + tuple(v+1 for v in bits(F & ~(N[i]|N[j]|N[k]))))
        if (A[i] >> j) & (A[i] >> k) & (A[j] >> k) & 1:
            triangles.append(t)
    core += CardEnc.atleast(list(range(1,n+1)),bound=23,top_id=n,encoding=EncType.seqcounter).clauses

    for has_triangle in (True,False):
        fixed = [(0,0,0),(1,1,1)]
        if has_triangle:
            fixed += [(2,2,2),(0,1,2)]
        base = core + [[words.index(w)+1] for w in fixed]
        if not has_triangle:
            base += triangles
        no_isolates = dims == (3,4,4) and not has_triangle
        if no_isolates:
            base += [(-i-1,*(v+1 for v in bits(A[i]))) for i in range(n)]
        print("box",dims,"triangle",has_triangle,"no_isolates",no_isolates,
              "base clauses",len(base),flush=True)
        counts = Counter()
        deadline = monotonic() + (120 if no_isolates else 32)
        with Glucose4(bootstrap_with=base,with_proof=True) as solver:
            while monotonic() < deadline:
                timer = Timer(max(0.01,deadline-monotonic()),solver.interrupt)
                timer.start()
                try:
                    sat = solver.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                if sat is False:
                    proof = solver.get_proof()
                    print("UNSAT",dict(counts),"proof lines",len(proof),
                          "sha256",sha256(("\n".join(proof)+"\n").encode()).hexdigest(),
                          "RUP replay",verify_rup(base,proof),flush=True)
                    break
                if sat is None:
                    print("UNKNOWN",dict(counts),flush=True)
                    break
                S = sorted(x-1 for x in solver.get_model() if 1 <= x <= n)
                sm = sum(1 << v for v in S)
                assert len(S) >= 23
                assert not any(all(sm & (1 << (-x-1)) for x in p) for p in paths)
                assert all(sm & ~(N[i]|N[j]|N[k]) for i,j,k in combinations(S,3))
                unseen = sm
                components = []
                while unseen:
                    component = unseen & -unseen
                    front = component
                    while front:
                        adj = 0
                        for v in bits(front):
                            adj |= A[v]
                        front = adj & sm & ~component
                        component |= front
                    components.append(component)
                    unseen &= ~component
                if len(components) > 1:
                    counts["disconnected_models"] += 1
                    for part in components:
                        if part & 1:  # 000 is the retained root.
                            continue
                        border = 0
                        for v in bits(part):
                            border |= A[v]
                        pos = tuple(v+1 for v in bits(border & ~part))
                        for v in bits(part):
                            cut = (-v-1,*pos)
                            solver.add_clause(cut)
                            base.append(cut)
                            counts["connectivity_cuts"] += 1
                    continue
                hist,opening = game(S,N)
                counts["connected_models"] += 1
                print("connected",counts["connected_models"],
                      "words"," ".join("".join(map(str,words[v])) for v in S),
                      "fixed_point_(states,nonempty_openings)",hist,
                      "winning_opening",None if opening is None else [words[v] for v in opening],flush=True)
                if opening is None:
                    return True
                block = tuple(-v-1 if sm & (1 << v) else v+1 for v in range(n))
                solver.add_clause(block)
                base.append(block)
                if counts["connected_models"] == 10:
                    print("MODEL CAP",dict(counts),flush=True)
                    break
            else:
                print("TIME CAP",dict(counts),flush=True)
    return False

for dims in ((3,3,4),(3,4,4)):
    if experiment(dims):
        break
```
