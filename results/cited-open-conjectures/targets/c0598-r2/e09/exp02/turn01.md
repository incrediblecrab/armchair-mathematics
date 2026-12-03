```python
from itertools import product, combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def game(S, A):
    n = len(S)
    full = (1 << n) - 1
    N = [sum(1 << j for j,v in enumerate(S) if u == v or A[u] >> v & 1) for u in S]
    reach = 1
    while True:
        t = reach
        for i in bits(reach):
            t |= N[i]
        if t == reach:
            break
        reach = t
    if reach != full:
        return {"connected": False, "first_component": reach.bit_count()}

    nb = [list(bits(m)) for m in N]
    a = np.array(N, dtype=np.uint64)
    safe = np.uint64(full) ^ (a[:,None,None] | a[None,:,None] | a[None,None,:])
    U = np.array([(i,j,k) for i in range(n) for j in range(i,n) for k in range(j,n)]).T
    tables = []
    for h in range(0,n,8):
        tab = [0]*256
        for z in range(1,256):
            i = h + (z & -z).bit_length() - 1
            tab[z] = tab[z & (z-1)] | (N[i] if i < n else 0)
        tables.append(np.array(tab, dtype=np.uint64))
    W = safe
    hist = []
    while True:
        q = W[tuple(U)]
        hist.append((sum(int(x).bit_count() for x in q), int(np.count_nonzero(q))))
        reply = np.zeros_like(W)
        for i,tab in enumerate(tables):
            reply |= tab[(W >> (8*i)) & 255]
        for axis in range(3):
            old = np.moveaxis(reply,axis,0)
            new = np.empty_like(old)
            for i,neighbors in enumerate(nb):
                new[i] = np.bitwise_and.reduce(old[neighbors], axis=0)
            reply = np.moveaxis(new,0,axis)
        nxt = safe & reply
        assert np.all((nxt & W) == nxt)
        if np.array_equal(nxt, W):
            break
        W = nxt
    zero = np.flatnonzero(q == 0)
    return {"connected": True, "openings": len(q), "rounds_(states,nonempty_openings)": hist,
            "winning_opening_global_ids": [S[i] for i in U[:,zero[0]]] if len(zero) else None}

def run(dims):
    words = list(product(*(range(d) for d in dims)))
    n = len(words)
    allv = (1 << n)-1
    A = [sum(1 << j for j,w in enumerate(words) if all(x!=y for x,y in zip(v,w))) for v in words]
    N = [m | (1 << i) for i,m in enumerate(A)]
    paths = []
    def extend(p,allowed):
        for v in bits(A[p[-1]] & allowed):
            if len(p) == 5:
                if p[0] < v:
                    paths.append(tuple(-i-1 for i in (*p,v)))
            else:
                extend((*p,v), allowed & ~N[p[-1]])
    for i in range(n):
        extend((i,), allv)
    tri = []
    clauses = []
    for i,j,k in combinations(range(n),3):
        t = (-i-1,-j-1,-k-1)
        if A[i] >> j & A[i] >> k & A[j] >> k & 1:
            tri.append(t)
        good = allv & ~(N[i] | N[j] | N[k])
        clauses.append(t + tuple(v+1 for v in bits(good)))
    clauses += CardEnc.atleast(list(range(1,n+1)), bound=23, top_id=n, encoding=EncType.seqcounter).clauses
    print("box",dims,"P6 supports",len(paths),"triples",n*(n-1)*(n-2)//6,"triangles",len(tri),flush=True)
    for branch in ("triangle","triangle-free"):
        fixed = [(0,0,0),(1,1,1)]
        if branch == "triangle":
            fixed += [(2,2,2),(0,1,2)]
        base = paths + clauses + [[words.index(w)+1] for w in fixed]
        if branch == "triangle-free":
            base += tri
        with Glucose4(bootstrap_with=base, with_proof=True) as solver:
            end = monotonic()+48
            count = 0
            while count < 3 and monotonic() < end:
                timer = Timer(max(0.01,end-monotonic()), solver.interrupt)
                timer.start()
                try:
                    sat = solver.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel()
                    timer.join()
                if sat is not True:
                    print(branch, "after",count,"models", "UNSAT" if sat is False else "UNKNOWN",
                          solver.accum_stats(),flush=True)
                    if sat is False:
                        proof = solver.get_proof()
                        print("proof lines",len(proof),"sha256",
                              sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)
                    break
                positive = set(x for x in solver.get_model() if 1 <= x <= n)
                S = [v for v in range(n) if v+1 in positive]
                assert len(S)>=23 and not any(all(-lit in positive for lit in p) for p in paths)
                sm = sum(1<<v for v in S)
                assert all(sm & ~(N[i]|N[j]|N[k]) for i,j,k in combinations(S,3))
                result = game(S,A)
                print(branch,"model",count+1,"words"," ".join("".join(map(str,words[v])) for v in S),
                      result,flush=True)
                if result.get("connected") and result["winning_opening_global_ids"] is None:
                    return True
                solver.add_clause([-i if i in positive else i for i in range(1,n+1)])
                count += 1
    return False

for dims in [(3,3,4),(3,4,4)]:
    if run(dims):
        break
```
