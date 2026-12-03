```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
V = range(14)
ALL = (1 << 14) - 1
X, Y = list(range(6)), list(range(6, 12))
Z = [12, 13]
deletions = [sum(1 << v for v in s) for k in range(3) for s in combinations(V, k)]
bc = int.bit_count

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length() - 1
        m ^= t

def reach(rows, root, allowed):
    seen = todo = 1 << root
    while todo:
        t = todo & -todo
        todo ^= t
        new = rows[t.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def experiment(placement, deadline):
    T = iter(Y)
    T = [12 if i == 2 else 13 if i == 5 else next(T) for i in range(8)]
    C = iter(X)
    C = [12 if i == placement[0] else 13 if i == placement[1] else next(C)
         for i in range(8)]
    H = []
    for i in range(8):
        H.append((T[i], C[i]))
        if i < 7:
            H.append((T[i+1], C[i]))
    assert len(set(H)) == 15 and all(u != v for u,v in H)
    print("placement", placement, "T", T, "C", C, "heavy", H, flush=True)
    pool = IDPool()
    fresh = pool.id
    clauses = []
    add = clauses.append

    def exactly(vs, k):
        clauses.extend(CardEnc.equals(vs, k, vpool=pool, encoding=EncType.seqcounter).clauses)

    A = {(u,v):fresh() for u in V for v in V if u != v and
         ((u in X and v in X+Z) or (u in Y+Z and v in Y) or
          (u in X and v in Y))}
    roots = [[fresh() for _ in X] for _ in range(2)]
    for g in roots:
        exactly(g, 1)
    for i,x in enumerate(X):
        for j,y in enumerate(Y):
            f = A[x,y]
            add([-f, roots[0][i]])
            add([-f, roots[1][j]])
            add([-roots[0][i], -roots[1][j], f])

    blocks = []
    for side,low in enumerate((X,Y)):
        cols = low + Z
        def arc(i,j):
            return A[low[i],cols[j]] if side == 0 else A[cols[j],low[i]]
        matrix = [[0 if low[i] == cols[j] else arc(i,j) for j in range(8)]
                  for i in range(6)]
        margins = [4 - sum(e[1-side] == c for e in H) for c in cols]
        assert sum(margins) == 17
        for i,row in enumerate(matrix):
            exactly([v for v in row if v] + [roots[side][i]], 3)
        for j,d in enumerate(margins):
            exactly([row[j] for row in matrix if row[j]], d)
        # With both hubs deleted, each low vertex must reach its root
        # inside this block (the Y block is transposed).
        for I in range(1,63):
            add([roots[side][i] for i in bits(I)] +
                [matrix[i][j] for i in bits(I) for j in bits(63 ^ I)])
        blocks.append((matrix,margins))

    @lru_cache(None)
    def block(side,I,J):
        matrix, margins = blocks[side]
        avail = [(63 ^ (1<<j) if j<6 else 63) & (~I if J>>j&1 else 63)
                 for j in range(8)]
        if any(bc(m)<d for m,d in zip(avail,margins)):
            return 0,0
        ok = I if I and (I | (J&63)) == 63 else 63
        # Capacitated Hall inequalities, simultaneously for all six roots.
        for U in range(1,64):
            short = 3*bc(U) - sum(min(d,bc(m&U)) for d,m in zip(margins,avail))
            if short > 1:
                return 0,0
            if short == 1:
                ok &= U
                if not ok:
                    return 0,0
        forbidden = [matrix[i][j] for i in bits(I) for j in bits(J) if matrix[i][j]]
        g = fresh()
        for v in forbidden:
            add([-g,-v])
        add([-g] + [roots[side][i] for i in bits(ok)])
        return g,ok

    tail = [sum(1<<j for j,(u,v) in enumerate(H) if u==w) for w in V]
    head = [sum(1<<j for j,(u,v) in enumerate(H) if v==w) for w in V]
    ts,hs = [0]*(ALL+1),[0]*(ALL+1)
    for m in range(1,ALL+1):
        t = m & -m
        i = t.bit_length()-1
        ts[m] = ts[m^t] | tail[i]
        hs[m] = hs[m^t] | head[i]

    on = [fresh() for _ in H]
    clauses.extend(CardEnc.atmost([-v for v in on], 1, vpool=pool,
                                  encoding=EncType.seqcounter).clauses)
    # Chosen cuts at a common head have disjoint L shores; at a common
    # tail they have disjoint R shores. Only impose this for chosen cuts.
    tags = [[[fresh() for _ in V] for _ in range(2)] for e in H]
    used = [[False,False] for e in H]
    for e,(u,v) in enumerate(H):
        for f,(w,t) in enumerate(H[:e]):
            for side,common in enumerate((v==t,u==w)):
                if common:
                    used[e][side] = used[f][side] = True
                    for i in V:
                        add([-tags[e][side][i],-tags[f][side][i]])

    options = [[] for _ in H]
    bypair = [[[] for _ in H] for _ in range(36)]
    for S in deletions[15:]:
        assert bc(S)==2
        A0 = ALL ^ S
        L = A0
        while L:
            R = A0 ^ L
            edge = ts[L] & hs[R]
            if edge and not (edge & (edge-1)) and bc(L)>=2 and bc(R)>=2:
                e = edge.bit_length()-1
                I, K = L&63, (R>>6)&63
                p,ar = block(0,I,(R&63) | ((R>>12)<<6))
                if ar:
                    q,br = block(1,K,((L>>6)&63) | ((L>>12)<<6))
                    if br:
                        pairs = [6*i+j for i in bits(ar) for j in bits(br)
                                 if not ((I>>i&1) and (K>>j&1))]
                        if pairs:
                            s = fresh()
                            options[e].append(s)
                            add([-s,p])
                            add([-s,q])
                            for i in bits(I & ar):
                                add([-s,-roots[0][i]] +
                                    [roots[1][j] for j in bits(br & ~K)])
                            for d,m in enumerate((L,R)):
                                if used[e][d]:
                                    for w in bits(m):
                                        add([-s,tags[e][d][w]])
                            for h in pairs:
                                bypair[h][e].append(s)
            L = (L-1) & A0
    for e,opts in enumerate(options):
        add([-on[e]] + opts)
    local = [sum(bool(o) for o in row) for row in bypair]
    print("single-arc witness options", list(map(len,options)),
          "locally eligible heavy counts over 36 roots",dict(Counter(local)),flush=True)
    for h,row in enumerate(bypair):
        i,j = divmod(h,6)
        for e,opts in enumerate(row):
            if len(opts) < len(options[e]):
                add([-roots[0][i],-roots[1][j],-on[e]] + opts)

    print("CNF",pool.top,len(clauses),"elapsed",round(monotonic()-start,1),flush=True)
    with Solver(name="g4",bootstrap_with=clauses) as sat:
        cuts = set()
        def search(assumptions, budget):
            while monotonic()<deadline:
                sat.conf_budget(budget)
                ans = sat.solve_limited(assumptions=assumptions)
                if ans is not True:
                    return "UNSAT" if ans is False else "UNKNOWN"
                model = {l for l in sat.get_model() if l>0}
                edges = sorted(H + [e for e,v in A.items() if v in model])
                out,inc = [0]*14,[0]*14
                for u,v in edges:
                    out[u] |= 1<<v
                    inc[v] |= 1<<u
                assert len(edges)==50
                assert [bc(m) for m in out] == [3]*6+[4]*8
                assert [bc(m) for m in inc] == [4]*6+[3]*6+[4]*2
                bad = set()
                for S in deletions:
                    alive = ALL^S
                    root = (alive&-alive).bit_length()-1
                    for rev,rows in enumerate((out,inc)):
                        L = reach(rows,root,alive)
                        R = alive ^ L
                        if R:
                            U,W = (R,L) if rev else (L,R)
                            assert all(not ((U>>u&1) and (W>>v&1)) for u,v in H)
                            c = tuple(sorted(A[u,v] for u in bits(U) for v in bits(W)
                                             if (u,v) in A))
                            bad.add(c)
                if bad:
                    assert bad.isdisjoint(cuts)
                    for c in bad:
                        sat.add_clause(list(c))
                    cuts.update(bad)
                    continue
                cert = {}
                for u,v in edges:
                    out[u] ^= 1<<v
                    for S in deletions:
                        if not ((S>>u | S>>v)&1) and not (reach(out,u,ALL^S)>>v&1):
                            cert[u,v] = list(bits(S))
                            break
                    out[u] ^= 1<<v
                missing = [e for e in edges if e not in cert]
                assert len(missing)<=1 and all(e in H for e in missing)
                print("STRONG MODEL",placement,"bridge",
                      [(u,v) for u,v in edges if u in X and v in Y],
                      "106 deletion tests passed; removable",missing,
                      "degrees (in,out)",list(zip(map(bc,inc),map(bc,out))),
                      "arc:separator",[(e,cert.get(e)) for e in edges],flush=True)
                return "SAT"
            return "UNKNOWN"

        results = {}
        # A global UNSAT covers every one of the 36 bridge assumptions.
        for h in sorted(range(36),key=lambda h:local[h]):
            if local[h]<14:
                results[h] = ("UNSAT","UNSAT")
        if len(results)<36:
            g = search([],12000)
            print("global >=14",g,flush=True)
            if g=="UNSAT":
                results = {h:("UNSAT","UNSAT") for h in range(36)}
            else:
                g15 = search(on,12000)
                print("global 15",g15,flush=True)
                for h in sorted(range(36),key=lambda h:local[h]):
                    if h in results or monotonic()>=deadline:
                        continue
                    i,j=divmod(h,6)
                    base=[roots[0][i],roots[1][j]]
                    a14=search(base,4500)
                    a15=("UNSAT" if a14=="UNSAT" or g15=="UNSAT" or local[h]<15
                         else search(base+on,4500))
                    results[h]=(a14,a15)
        print("RESULT",placement,"by (X index,Y index), thresholds (14,15)",
              {divmod(h,6):r for h,r in sorted(results.items())},
              "distinct strength cuts",len(cuts),"elapsed",round(monotonic()-start,1),
              flush=True)

experiment((0,7), start+135)
experiment((5,2), start+280)
```
