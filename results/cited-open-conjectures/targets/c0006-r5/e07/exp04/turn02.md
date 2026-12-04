```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np

toggle = {(i,j) for i,js in {
    1:(25,26), 2:(7,8), 3:(8,), 4:(6,7,8,25,26),
    5:(6,7,8,9,25,26), 21:(25,27), 22:(25,26,27), 23:(25,26)
}.items() for j in js}
def blue(i,j):
    a,b = sorted((i,j))
    return (b-a < 5) ^ ((a,b) in toggle)

MC = ((0,1),(1,2),(2,3),(3,4),(4,5),(0,5))
AP = ((0,5),(1,5),(1,4),(2,4),(2,3))
@lru_cache(None)
def sextuples(n):
    return np.array(list(combinations(range(n),6)), dtype=np.int16).T.copy()

def counts(B):
    a,b,c,d,e,f = sextuples(len(B))
    return (int((~(B[a,b]|B[b,c]|B[c,d]|B[d,e]|B[e,f]|B[a,f])).sum()),
            int((B[a,f]&B[b,f]&B[b,e]&B[c,e]&B[c,d]).sum()))

def fixed_gap_cnf(core, gaps):
    seq = []
    for i in range(len(core)+1):
        seq.extend(-j-1 for j,g in enumerate(gaps) if g == i)
        if i < len(core):
            seq.append(core[i])
    n = len(seq)
    K = np.zeros((n,n), dtype=np.int16)
    H = 1000
    var = 0
    for i,j in combinations(range(n),2):
        x,y = seq[i],seq[j]
        if min(x,y) > 0:
            entry = H if blue(x,y) else -H
        else:
            var += 1
            entry = var
        K[i,j] = K[j,i] = entry
    assert var == comb(n,2)-comb(len(core),2)

    q = sextuples(n)
    clauses = []
    for edges, sign in ((MC,1),(AP,-1)):
        cols = [K[q[i],q[j]] for i,j in edges]
        keep = ~np.logical_or.reduce([col == sign*H for col in cols])
        rows = np.column_stack([col[keep] for col in cols])
        rows[abs(rows) == H] = 0
        rows.sort(axis=1)
        masks = {sum(1 << (int(x)-1) for x in row if x)
                 for row in np.unique(rows,axis=0)}
        for m in sorted(masks):
            # A clause containing a smaller same-sign clause is redundant.
            s = (m-1)&m
            while s and s not in masks:
                s = (s-1)&m
            if m and s in masks:
                continue
            clauses.append((m,0) if sign == 1 else (0,m))
    return clauses, K

def dpll(clauses):
    nodes = 0
    def visit(T,F):
        nonlocal nodes
        nodes += 1
        while True:
            before = T|F
            choice = 0
            for p,n in clauses:
                if p&T or n&F:
                    continue
                rem = (p|n) & ~(T|F)
                if not rem:
                    return None
                if rem & (rem-1) == 0:
                    if p:
                        T |= rem
                    else:
                        F |= rem
                elif not choice or rem.bit_count() < choice.bit_count():
                    choice = rem
            if before == T|F:
                break
        if not choice:
            return T
        bit = choice & -choice
        ans = visit(T,F|bit)
        return visit(T|bit,F) if ans is None else ans
    model = visit(0,0)
    return model,nodes

def run():
    for deleted in ((6,), (6,14)):
        core = [i for i in range(1,28) if i not in deleted]
        good = []
        bad_ap = []
        for direction in (1,-1):
            order = core[::direction]
            for k in range(len(core)):
                o = order[k:]+order[:k]
                B = np.array([[i != j and blue(i,j) for j in o] for i in o])
                r,p = counts(B)
                assert r == 0
                if p:
                    bad_ap.append(p)
                else:
                    good.append((direction,o))
        print("deleted",deleted,"clean (direction,first):",
              [(s,o[0]) for s,o in good], "AP count range on rejected cuts:",
              (min(bad_ap),max(bad_ap)),flush=True)
        for _,o in good:
            live = {()}
            for h in range(1,29-len(o)):
                placements = list(combinations_with_replacement(range(len(o)+1),h))
                trials = [g for g in placements if
                          all(g[:i]+g[i+1:] in live for i in range(h))]
                live = set()
                unsat_nodes = []
                for g in trials:
                    clauses,K = fixed_gap_cnf(o,g)
                    model,nodes = dpll(clauses)
                    if model is None:
                        unsat_nodes.append(nodes)
                        continue
                    B = K == 1000
                    for i,j in combinations(range(len(K)),2):
                        v = int(K[i,j])
                        if 0 < v < 1000:
                            B[i,j] = B[j,i] = bool(model & (1 << (v-1)))
                    assert counts(B) == (0,0)
                    live.add(g)
                    if len(B) == 28:
                        edges = {(i+1,j+1) for i,j in combinations(range(28),2) if B[i,j]}
                        r = p = checked = 0
                        for a,b,c,d,e,f in combinations(range(1,29),6):
                            checked += 1
                            r += edges.isdisjoint(((a,b),(b,c),(c,d),(d,e),(e,f),(a,f)))
                            p += all(x in edges for x in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                        assert (checked,r,p) == (376740,0,0)
                        print("COUNTEREXAMPLE blue edges",sorted(edges),
                              "all others red; certificate",(checked,r,p),flush=True)
                        return
                print("stars",h,"all",len(placements),"tested",len(trials),
                      "SAT gap tuples",sorted(live),
                      "UNSAT DPLL nodes (sum,max)",(sum(unsat_nodes),max(unsat_nodes,default=0)),
                      flush=True)
run()
```
