```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import multiprocessing as mp
import time, zlib, base64
import numpy as np
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def components(A, mask):
    while mask:
        q = mask & -mask
        seen = q
        while q:
            b = q & -q
            q ^= b
            new = A[b.bit_length()-1] & mask & ~seen
            q |= new
            seen |= new
        yield seen
        mask ^= seen

def copwin_component(C, m):
    while m & (m-1):
        for v in bits(m):
            nv = C[v] & m
            if any(not (nv & ~C[w]) for w in bits(nv ^ (1 << v))):
                m ^= 1 << v
                break
        else:
            return False
    return True

def paths6(A):
    full = (1 << len(A))-1
    def extend(path, available):
        v = path[-1]
        cand = A[v] & available
        if len(path) == 5:
            for w in bits(cand):
                if path[0] < w:
                    yield path + (w,)
        else:
            rest = available & ~A[v] & ~(1 << v)
            for w in bits(cand):
                yield from extend(path + (w,), rest)
    for v in range(len(A)):
        yield from extend((v,), full ^ (1 << v))

def game(C, k):
    # W[c_1,...,c_k] is a bit set of robber vertices before a cop turn.
    n = len(C)
    full = (1 << n)-1
    nb = [list(bits(m)) for m in C]
    shape = (n,)*k
    safe = np.full(shape, full, dtype=np.uint32)
    for d in range(k):
        dims = [1]*k
        dims[d] = n
        safe &= np.array([full ^ m for m in C], dtype=np.uint32).reshape(dims)
    tabs = []
    for i in range(0,n,8):
        t = [0]*256
        for j in range(1,256):
            v = i+(j & -j).bit_length()-1
            t[j] = t[j & (j-1)] | (C[v] if v<n else 0)
        tabs.append(np.array(t, dtype=np.uint32))
    W = safe
    rounds = 0
    while True:
        T = np.zeros(shape,dtype=np.uint32)
        for j,t in enumerate(tabs):
            T |= t[(W >> (8*j)) & 255]
        for d in range(k):
            M = np.moveaxis(T,d,0)
            U = np.empty_like(M)
            for a in range(n):
                U[a] = np.bitwise_and.reduce(M[nb[a]],axis=0)
            T = np.moveaxis(U,0,d)
        V = T & safe
        assert np.all((V & W) == V)
        if np.array_equal(V,W):
            return W, rounds
        W = V
        rounds += 1

def independent_p6_count(A):
    ans = 0
    for t in combinations(range(len(A)),6):
        m = sum(1 << x for x in t)
        if sorted((A[x]&m).bit_count() for x in t) == [1,1,2,2,2,2]:
            ans += int(next(components(A,m)) == m)
    return ans

def batch(n, deadline):
    vs = range(n)
    pairs = list(combinations(vs,2))
    triples = list(combinations(vs,3))
    full = (1 << n)-1
    blocks = [list(range(6)),list(range(6,10)),list(range(10,15)),
              list(range(15,21))] + [[i] for i in range(21,n)]
    S = Minisat22()
    E = [[0]*n for _ in vs]
    for i,(a,b) in enumerate(pairs,1):
        E[a][b] = E[b][a] = i
    top = len(pairs)
    fixed = {}
    def fix(a,b,value):
        e = E[a][b]
        assert e not in fixed or fixed[e] == value
        fixed[e] = value
        S.add_clause([e if value else -e])
    for B in blocks[:4]:
        for i,j in combinations(range(len(B)),2):
            fix(B[i],B[j],j-i in (1,len(B)-1))
    for j,B in enumerate(blocks[1:4]):
        for a in (j,j+3):
            for b in B:
                fix(a,b,False)

    # Every block is internally connected; impose all cuts of their quotient.
    for mask in range(1,1 << (len(blocks)-1)):
        X = {v for i,B in enumerate(blocks[1:]) if (mask>>i)&1 for v in B}
        S.add_clause([E[a][b] for a in X for b in vs if b not in X])

    # Exact P6 clauses involving five vertices from either fixed hexagon.
    for B in (blocks[0],blocks[3]):
        for x in vs:
            if x in B:
                continue
            for i in range(6):
                for d in (-1,1):
                    p = [B[(i+d*j)%6] for j in range(5)]
                    S.add_clause([-E[x][p[0]]] + [E[x][v] for v in p[1:]])

    bi = {v:i for i,B in enumerate(blocks) for v in B}
    if n == 24:
        # A phase hint, not a restriction: substitute six modules in a C6.
        pos = list(range(6)) + [0]*4 + [1]*5 + [2]*6 + [3,4,5]
        hint = {(a,b): (pos[a]-pos[b])%6 in (1,5) for a,b in pairs}
    else:
        private = {0,6,10,15}
        hint = {(a,b): bi[a]!=bi[b] and a not in private and b not in private
                for a,b in pairs}
    phases = [(1 if fixed.get(E[a][b],hint[a,b]) else -1)*E[a][b]
              for a,b in pairs]
    S.set_phases(phases)

    dom_added = set()
    def forbid_dom(t):
        nonlocal top
        ws = []
        for x in vs:
            if x in t:
                continue
            es = [E[a][x] for a in t]
            if any(fixed.get(e) is True for e in es):
                continue
            es = [e for e in es if e not in fixed]
            if not es:
                return
            if len(es)==1:
                ws.append(-es[0])
            else:
                top += 1
                ws.append(top)
                for e in es:
                    S.add_clause([-top,-e])
        S.add_clause(ws)

    rvars = {}
    def residual_var(a,b,x):
        nonlocal top
        key = (a,b,x)
        if key not in rvars:
            es = sorted({E[a][x],E[b][x]})
            top += 1
            rvars[key] = top
            for e in es:
                S.add_clause([-top,-e])
            S.add_clause([top]+es)
        return rvars[key]

    cuts = set()
    stat = Counter()
    best = -1
    bestdata = None
    last = time.monotonic()
    stop = "time budget"
    while time.monotonic() < deadline:
        if time.monotonic()-last > 55:
            print("PROGRESS",n,dict(stat),"best",best,flush=True)
            last = time.monotonic()
        S.conf_budget(600)
        ok = S.solve_limited()
        if ok is None:
            stat["conflict_budget_chunks"] += 1
            continue
        if not ok:
            stop = "UNSAT after necessary cuts and any game-tested graph exclusions"
            break
        stat["SAT_graphs"] += 1
        M = S.get_model()
        A = [0]*n
        for a,b in pairs:
            if M[E[a][b]-1] > 0:
                A[a] |= 1 << b
                A[b] |= 1 << a
        C = [A[a] | (1 << a) for a in vs]
        assert next(components(A,full)) == full

        dominated = [t for t in triples if C[t[0]]|C[t[1]]|C[t[2]] == full]
        for t in dominated[:24]:
            assert t not in dom_added
            dom_added.add(t)
            forbid_dom(t)
            stat["triple_constraints"] += 1

        npaths = 0
        for p in paths6(A):
            cl = []
            for i,j in combinations(range(6),2):
                e = E[p[i]][p[j]]
                if e not in fixed:
                    cl.append(-e if j==i+1 else e)
            key = tuple(sorted(cl))
            if key not in cuts:
                cuts.add(key)
                S.add_clause(cl)
                stat["lazy_P6_clauses"] += 1
            npaths += 1
            if npaths == 160:
                break
        if dominated or npaths:
            continue

        stat["completed"] += 1
        fail = []
        pass_distinct = pass_equal = 0
        for a,b in combinations_with_replacement(vs,2):
            R = full & ~(C[a]|C[b])
            if any(not copwin_component(C,K) for K in components(A,R)):
                pass_distinct += int(a!=b)
                pass_equal += int(a==b)
            else:
                fail.append((R.bit_count(),a,b,R))
        stat["all_distinct_pass"] += int(pass_distinct==len(pairs))
        score = pass_distinct*(n+1) + pass_equal
        if score > best:
            best = score
            w2,rounds2 = game(C,2)
            bestdata = dict(pass_distinct=pass_distinct, distinct_total=len(pairs),
                            pass_repeated=pass_equal, two_cops_win=bool(np.any(w2==0)),
                            two_cop_updates=rounds2,
                            first_failed=min(fail) if fail else None,
                            adjacency_hex=[format(m,"x") for m in A])
            print("BEST",n,bestdata,flush=True)

        if pass_distinct==len(pairs):
            W,rounds = game(C,3)
            stat["three_cop_games"] += 1
            if np.all(W!=0):
                assert independent_p6_count(A)==0
                T = list(combinations_with_replacement(vs,3))
                data = b"".join(int(W[t]).to_bytes(3,"little") for t in T)
                print("REFUTATION",n,"neighbors", [list(bits(m)) for m in A],
                      "P6_count",0,"triples",len(T),"nonempty",sum(bool(W[t]) for t in T),
                      "updates",rounds,"total_states",sum(int(W[t]).bit_count() for t in T),
                      "W_lex_multisets_3bytes_le_zlib_b64",
                      base64.b64encode(zlib.compress(data)).decode(),flush=True)
                stop = "certified counterexample"
                break

        if fail:
            # Preserve the residual vertex set and every internal edge/nonedge.
            # Then the same dismantlings still win; exclude that entire case.
            for _,a,b,R in sorted(fail)[:6]:
                cl = []
                for x in vs:
                    if x!=a and x!=b:
                        h = residual_var(a,b,x)
                        cl.append(-h if (R>>x)&1 else h)
                for x,y in combinations(bits(R),2):
                    cl.append(-E[x][y] if A[x] & (1<<y) else E[x][y])
                S.add_clause(cl)
                stat["guard_cuts"] += 1
        else:
            S.add_clause([-E[a][b] if A[a]&(1<<b) else E[a][b] for a,b in pairs])
    print("END",n,stop,dict(stat),"best",bestdata,flush=True)
    S.delete()

if __name__ == "__main__":
    ctx = mp.get_context("fork")
    start = time.monotonic()
    jobs = [ctx.Process(target=batch,args=(n,start+291)) for n in (21,24)]
    for p in jobs:
        p.start()
    for p in jobs:
        p.join(max(0,start+297-time.monotonic()))
    for p in jobs:
        if p.is_alive():
            p.terminate()
            p.join()
            print("HARD TIMEOUT",p.name,flush=True)
        elif p.exitcode:
            print("WORKER ERROR",p.name,p.exitcode,flush=True)
```
