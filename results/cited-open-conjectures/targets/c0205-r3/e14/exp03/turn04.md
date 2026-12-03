```python
import itertools
import multiprocessing as mp
import random
import time

import networkx as nx
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Minisat22


seeds = {
    (6, "star"): [
        [278,2097704,525384,264320,528480,73856,2375808,229376,1054208,272384,1591296,229376,3170304,425984,360448,458752,524,1036,16432,2099,963,12545],
        [278,66088,2491464,133248,790624,532608,1130624,360448,71168,75776,346112,1146880,1138688,360448,360448,2293760,261,2097161,82944,35697,524982,421898]],
    (6, "path"): [
        [278,2097704,525384,67712,528480,3154048,82048,425984,529920,1320960,3164160,229376,155648,425984,360448,458752,16393,4616,4256,83,8453,3414],
        [131350,66088,132168,133248,266336,598144,278656,2392064,2364928,1320960,346112,2392064,548864,360448,360448,1376256,4099,1036,1081856,8531,741565,297280]],
    (8, "star"): [
        [278,1049128,4195400,526464,4198496,139392,10502272,360448,2102784,75776,2639872,12615680,8478720,688128,425984,917504,524802,532,65584,10272,4867,457,263177,1130500],
        [786710,2097704,66632,8390784,13373536,4202624,409728,8945664,595456,2107392,1198080,229376,1138688,229376,1212416,458752,4101,33793,32836,280,180225,4194850,2097698,534936]],
    (8, "path"): [
        [5243158,8389160,1049672,8390784,1052768,4464768,540800,2654208,71168,8923136,6309888,425984,90112,819200,229376,458752,12289,524360,528392,18496,2130227,65669,1286,131664],
        [590102,262696,132168,526464,5247072,8659072,1065088,2392064,71168,8660992,804864,425984,4218880,2392064,425984,458752,139265,1048642,8388768,278784,360515,4723997,47132,2392576]]
}
# The sixth-line eight/star seed in output 1 has row 3 equal to 526464.
# Use the unambiguous seven-critical-cover seed alone in that case.
seeds[8, "star"] = seeds[8, "star"][1:]


def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b


def reach(rows, u, live, goal=0):
    seen = todo = 1 << u
    while todo and not seen & goal:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length() - 1] & live & ~seen
        todo |= new
        seen |= new
    return seen


def run(extra, shape):
    end = time.monotonic() + 278
    rng = random.Random(470 + extra + (shape == "star"))
    tag = extra, shape
    n = 16 + extra
    V = range(n)
    full = (1 << n) - 1
    mid = {3,5,9} if shape == "star" else {3,6,12}
    A = {v for v in range(16) if v in mid or v.bit_count() >= 3}
    A.update(range(16, 16 + extra//2))
    fixed = {(u,u | 1<<i) for u in range(16) for i in range(4) if not u & (1<<i)}
    F = {e for e in fixed if e[0] not in A and e[1] in A}
    pool = IDPool()
    opt = {(u,v): pool.id() for u in V for v in V if u != v and max(u,v) >= 16}
    optH = {e:p for e,p in opt.items() if e[0] not in A and e[1] in A}
    sat = Minisat22()
    for v in V:
        for i, low in ((0,v in A), (1,v not in A)):
            k = (3 if low else 4) - sum(e[i] == v for e in fixed)
            xs = [p for e,p in opt.items() if e[i] == v]
            if low or k > 0:
                enc = CardEnc.equals if low else CardEnc.atleast
                sat.append_formula(enc(lits=xs, bound=k, vpool=pool).clauses)
    tot = ITotalizer(lits=list(optH.values()), ubound=min(40,len(optH)), top_id=pool.top)
    sat.append_formula(tot.cnf.clauses)

    dels = [sum(1<<v for v in s) for k in range(3) for s in itertools.combinations(V,k)]
    valid = {(u,v):[s for s in dels if not s & ((1<<u)|(1<<v))]
             for u,v in set(optH) | F}
    bank = []
    cuts = set()
    seen = set()
    best = None
    bestrow = None
    bestrem = None
    models = strong = rounds = 0

    def analyze(rows, seed=False):
        nonlocal best, bestrow, bestrem, strong
        es = {(u,v) for u in V for v in bits(rows[u])}
        assert fixed <= es <= fixed | opt.keys()
        cols = [0]*n
        for u,v in es:
            cols[v] |= 1<<u
        for v in V:
            d,i = rows[v].bit_count(),cols[v].bit_count()
            assert (d==3 and i>=4) if v in A else (d>=4 and i==3)
        failed = set()
        for S in dels:
            live = full ^ S
            root = (live & -live).bit_length()-1
            L = reach(rows,root,live)
            R = reach(cols,root,live)
            if L != live:
                failed.add((L,live ^ L))
            if R != live:
                failed.add((live ^ R,R))
        if failed:
            assert not seed
            for L,R in failed:
                c = tuple(opt[u,v] for u in bits(L) for v in bits(R) if (u,v) in opt)
                if c not in cuts:
                    sat.add_clause(list(c))
                    cuts.add(c)
            return
        strong += 1
        H = sorted(es & (F | optH.keys()))
        witnesses = {}
        rem = []
        for u,v in H:
            pair = u,v
            rows[u] ^= 1<<v
            cols[v] ^= 1<<u
            ws = set()
            for S in valid[pair]:
                L = reach(rows,u,full ^ S,1<<v)
                if L & (1<<v):
                    continue
                R = full ^ (L | S)
                ws.add((L,R))
                R = reach(cols,v,full ^ S)
                ws.add((full ^ (R | S),R))
            if ws:
                witnesses[pair] = sorted(ws)
            else:
                rem.append(pair)
            rows[u] ^= 1<<v
            cols[v] ^= 1<<u
        score = len(rem),len(H)
        if best is None or score < best:
            best,bestrow,bestrem = score,rows[:],rem[:]
            print("BEST",tag,score,"m",len(es),"fixed_critical",
                  len(F & witnesses.keys()),"round",rounds,flush=True)
        if witnesses and tuple(rows) not in seen:
            bank.append((score, witnesses))
            if len(bank)>64:
                bank.sort(key=lambda t:t[0])
                del bank[rng.randrange(24,len(bank))]
        seen.add(tuple(rows))

    for row in seeds[tag]:
        analyze(row[:],True)
    base = [sum(1<<v for u,v in fixed if u==a) for a in V]
    while time.monotonic()<end and best[0]:
        rounds += 1
        assumptions = set()
        selected = {}
        if bank and rng.random()<0.97:
            elite = min(bank,key=lambda t:t[0])
            pick = elite if rng.random()<0.4 else rng.choice(bank)
            keep = rng.choice((0.55,0.8,1.,1.,1.))
            for e,ws in pick[1].items():
                if rng.random()<keep:
                    selected[e] = rng.choice(ws)
            if rng.random()<0.3:
                e,ws = rng.choice(list(rng.choice(bank)[1].items()))
                selected.setdefault(e,rng.choice(ws))
        for e,(L,R) in selected.items():
            assert not any((u,v)!=e and (u,v) in fixed for u in bits(L) for v in bits(R))
            if e in opt:
                assumptions.add(opt[e])
            assumptions.update(-opt[u,v] for u in bits(L) for v in bits(R)
                               if (u,v)!=e and (u,v) in opt)
        if any(-p in assumptions for p in assumptions):
            continue
        # Given c pinned critical arcs, h-c upper-bounds the defect.
        # Occasionally allow slack to discover new compatible critical arcs.
        cap = min(len(tot.rhs)-1, max(0,best[0]+len(selected)-len(F)+rng.choice((-1,0,1,2,3,5))))
        assumptions.add(-tot.rhs[cap])
        sat.set_phases([p if rng.random()<0.2 else -p for p in opt.values()])
        for _ in range(8):
            if time.monotonic()>=end:
                break
            sat.conf_budget(300)
            ans = sat.solve_limited(assumptions=sorted(assumptions))
            if ans is not True:
                break
            models += 1
            pos = {p for p in sat.get_model() if p>0}
            rows = base[:]
            for (u,v),p in opt.items():
                if p in pos:
                    rows[u] |= 1<<v
            analyze(rows)
            if tuple(rows) in seen:
                sat.add_clause([-p if p in pos else p for p in opt.values()])
                break

    E = {(u,v) for u in V for v in bits(bestrow[u])}
    G = nx.DiGraph()
    G.add_nodes_from(V)
    G.add_edges_from(E)
    assert all(nx.is_strongly_connected(G.subgraph(list(bits(full ^ S)))) for S in dels)
    cert = []
    bypass = []
    for u,v in sorted(E):
        rows = bestrow[:]
        rows[u] ^= 1<<v
        for S in dels:
            if S & ((1<<u)|(1<<v)):
                continue
            L = reach(rows,u,full ^ S,1<<v)
            if not L & (1<<v):
                R = full ^ (L | S)
                assert [(a,b) for a in bits(L) for b in bits(bestrow[a]&R)] == [(u,v)]
                cert.append((u,v,L,S,R))
                break
        else:
            assert (u,v) in bestrem
            G.remove_edge(u,v)
            ps = list(nx.node_disjoint_paths(G,u,v,cutoff=3))
            interiors = [w for p in ps for w in p[1:-1]]
            assert len(ps)==3 and len(interiors)==len(set(interiors))
            bypass.append(((u,v),ps))
            G.add_edge(u,v)
    assert len(bypass)==best[0]==len(E)-len(cert)
    print("END",tag,"removable/heavy",best,"m",len(E),"deletions",len(dels),
          "critical",len(cert),"rows",bestrow,"removable_arcs",bestrem,
          "first_bypass",bypass[:1],"strong_models",strong,"models",models,
          "cuts",len(cuts),flush=True)
    if not bypass:
        print("ZERO",tag,"sole-crossing partitions",cert,flush=True)
    tot.delete()
    sat.delete()


if __name__=="__main__":
    ctx = mp.get_context("fork")
    jobs = [ctx.Process(target=run,args=tag) for tag in seeds]
    for j in jobs:
        j.start()
    for j in jobs:
        j.join()
    assert all(j.exitcode==0 for j in jobs)
```
