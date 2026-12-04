```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="s16-links-"))
source = r'''
import hashlib, itertools as it, random, threading, time
from collections import Counter
from pathlib import Path
import networkx as nx
import numpy as np
from pysat.solvers import Minicard

T = list(it.combinations(range(16), 2))
I, J = (4*np.asarray(T, dtype=np.uint64)).T
ALL = tuple(range(16))
U64 = np.uint64

def products(keys):
    # Swapping input positions computes t*c in the paper's convention.
    a = np.asarray(keys, dtype=U64).reshape(-1, 1)
    d = ((a >> I) ^ (a >> J)) & U64(15)
    return a ^ (d << I) ^ (d << J)

def pin(branch):
    q = list(ALL)
    for cyc in ([(0,1,2,3,4)] if branch == 0 else [(0,1,2,3),(4,5)]):
        for u,v in zip(cyc,cyc[1:]+cyc[:1]):
            q[u] = v
    return tuple(q)

def pack(q):
    return sum(x << (4*i) for i,x in enumerate(q))

def change(q, cyc):
    return sum((q[u]^q[v]) << (4*u) for u,v in zip(cyc,cyc[1:]+cyc[:1]))

def window(branch, k, four_k, rng):
    required, initial, proposals, groups = set(), set(), set(), []
    D = ((0,1),(2,3),(4,5),(6,7))
    links = set(it.combinations(D,2))
    for a,b,c,d in it.combinations(range(k),4):
        links.update([((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))])
    for h,q in enumerate((ALL,pin(branch))):
        root = pack(q)
        em = {e:change(q,e) for e in T}
        for s in it.combinations(range(four_k),4):
            for tail in it.permutations(s[1:]):
                initial.add(root ^ change(q,(s[0],)+tail))
        def group(kind, base, used):
            free = [x for x in ALL if x not in used]
            E = list(it.combinations(free,2))
            rows = [base ^ em[e] for e in E]
            required.update(rows)
            if kind == "layer":
                initial.update(rows)
            groups.append((h,kind,base,E,rows,em))
            # Seed two genuine perfect matchings, without fixing their variables.
            # The round-robin factors of K12 and K13 each have six disjoint edges.
            for _ in range(2):
                rng.shuffle(free)
                n = len(free) if len(free)%2 else len(free)-1
                for r in range(n):
                    F = [tuple(sorted((free[(r-i)%n],free[(r+i)%n])))
                         for i in range(1,(n+1)//2)]
                    if len(free)%2 == 0:
                        F.append(tuple(sorted((free[r],free[-1]))))
                    rng.shuffle(F)
                    assert len(F) == 6
                    for e,f in zip(F[::2],F[1::2]):
                        proposals.add(base ^ em[e] ^ em[f])
        for a,b,c in it.combinations(range(k),3):
            for cyc in [(a,b,c),(a,c,b)]:
                group("layer",root ^ change(q,cyc),cyc)
        for e,f in sorted(links):
            group("link",root ^ em[e] ^ em[f],e+f)
    required.update(initial)
    return sorted(required),initial,proposals,groups

def run(branch,k,four_k,draw,previous,seconds,out):
    start = time.monotonic()
    seed = 160000 + 101*branch + 17*k + four_k
    rng = np.random.default_rng(seed)
    rows,initial,proposals,groups = window(branch,k,four_k,random.Random(seed))
    pins = [pack(ALL),pack(pin(branch))]
    R = np.asarray(rows,dtype=U64)
    parts = [np.asarray(sorted(proposals | set(previous) | set(pins)),dtype=U64)]
    for seg in np.array_split(R,max(1,(len(R)+511)//512)):
        a = products(seg)
        parts.append(a[np.arange(len(seg))[:,None],
                       rng.integers(120,size=(len(seg),draw))].ravel())
    K = np.unique(np.concatenate(parts))
    keep = np.ones(len(K),dtype=bool)
    for p in pins:
        d = K ^ U64(p)
        w = np.zeros(len(K),dtype=np.uint8)
        for i in range(16):
            w += ((d >> U64(4*i)) & U64(15)) != 0
        keep &= (w == 0) | (w >= 5)
    K = K[keep]
    padded = np.append(K,U64(2**64-1))
    ids = {int(v):i+1 for i,v in enumerate(K)}
    def incid(keys):
        for j in range(0,len(keys),384):
            a = products(keys[j:j+384])
            ix = np.searchsorted(K,a)
            ix = np.where(padded[ix] == a,ix+1,0)
            for x in ix:
                yield x[x!=0].tolist()
    print("instance",branch,k,four_k,"rows",len(R),"centers",len(K),
          "layer/link groups",dict(Counter(g[1] for g in groups)),flush=True)
    byrow = dict(zip(rows,incid(R)))
    if any(not x for x in byrow.values()):
        print("sample pool misses a row; not branch infeasibility",flush=True)
        return previous
    geometry = []
    for h,kind,base,E,rr,em in groups:
        inside = {}
        for u,e in enumerate(E):
            for v in range(u):
                f = E[v]
                if e[0] in f or e[1] in f:
                    continue
                z = ids.get(base ^ em[e] ^ em[f])
                if z is not None:
                    inside[z] = (u,v)
        geometry.append((h,kind,rr,inside))
    with Minicard() as s:
        def amo(v):
            if len(v)==2:
                s.add_clause([-v[0],-v[1]])
            elif len(v)>2:
                s.add_atmost(v,1)
        s.add_clause([len(K),-len(K)])
        for p in pins:
            s.add_clause([ids[p]])
        for r,v in byrow.items():
            amo(v)
            if r in initial:
                s.add_clause(v)
        if previous:
            s.set_phases([ids[c] for c in previous])
        separated = False
        rounds = learned = 0
        while True:
            left = seconds-(time.monotonic()-start)
            if left <= 0:
                print("budget exhausted",branch,k,four_k,rounds,learned,flush=True)
                return previous
            timer = threading.Timer(left,s.interrupt)
            timer.daemon = True
            timer.start()
            try:
                ans = s.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel()
            if ans is not True:
                print("interrupted" if ans is None else "UNSAT in sampled pool only",
                      branch,k,four_k,rounds,learned,flush=True)
                return previous
            chosen = {v for v in s.get_model() if v>0}
            C = K[np.asarray(sorted(chosen),dtype=np.int64)-1]
            V = products(C).ravel()
            V.sort()
            bad = np.unique(V[1:][V[:-1]==V[1:]])
            rounds += 1
            if len(bad):
                for v in incid(bad):
                    amo(v)
                learned += len(bad)
            if not separated:
                failures = oddcuts = 0
                for _,kind,rr,inside in geometry:
                    if kind != "link":
                        continue
                    occupied = [chosen.intersection(byrow[r]) for r in rr]
                    rest = {u for u,x in enumerate(occupied) if not x}
                    G = nx.Graph()
                    G.add_nodes_from(sorted(rest))
                    G.add_edges_from((u,v) for u,v in inside.values()
                                     if u in rest and v in rest)
                    if 2*len(nx.max_weight_matching(G,maxcardinality=True)) == len(rest):
                        continue
                    failures += 1
                    # If these hits stay and no new external center hits rest,
                    # the failed maximum matching makes completion impossible.
                    locked = {z for x in occupied for z in x}
                    ext = {z for u in rest for z in byrow[rr[u]] if z not in inside}
                    s.add_clause(sorted(ext)+[-z for z in sorted(locked)])
                    for U in nx.connected_components(G):
                        if len(U)%2:
                            cut = {z for u in U for z in byrow[rr[u]]
                                   if z not in inside or
                                   not all(x in U for x in inside[z])}
                            s.add_clause(sorted(cut))
                            oddcuts += 1
                # Exact row clauses imply the odd cut for every U, not just
                # the separated ones: every internal edge of U contributes two.
                for r in rows:
                    if r not in initial:
                        s.add_clause(byrow[r])
                separated = True
                print("failed residual matchings",failures,"odd cuts",oddcuts,
                      "first collision products",len(bad),flush=True)
                continue
            if len(bad):
                if rounds in (5,15,40):
                    print("refinement",branch,rounds,len(bad),learned,flush=True)
                continue
            assert len(V)==120*len(C) and np.all(V[1:]!=V[:-1])
            ix = np.searchsorted(V,R)
            assert np.all(ix<len(V)) and np.array_equal(V[ix],R)
            assert set(pins) <= set(map(int,C))
            counts, reuse = Counter(), [Counter(),Counter()]
            for h,kind,rr,inside in geometry:
                picked = chosen.intersection(inside)
                hits = set()
                for z in picked:
                    u,v = inside[z]
                    assert u not in hits and v not in hits
                    assert chosen.intersection(byrow[rr[u]]) == {z}
                    assert chosen.intersection(byrow[rr[v]]) == {z}
                    hits.update((u,v))
                    if kind == "link":
                        reuse[h][z] += 1
                counts[h,kind,"internal pairs"] += len(picked)
                counts[h,kind,"external rows"] += len(rr)-len(hits)
            path = Path(out)/f"b{branch}-k{k}-f{four_k}.npy"
            np.save(path,C)
            print("CERTIFIED PATCH",branch,k,four_k,"required",len(R),
                  "centers",len(C),"distinct products",len(V),
                  "models",rounds,"learned product constraints",learned,
                  "matching counts",dict(sorted(counts.items())),
                  "four-edge reuse histograms",[dict(sorted(Counter(v.values()).items())) for v in reuse],
                  "sha256(sorted little-endian uint64 centers)",
                  hashlib.sha256(C.astype("<u8").tobytes()).hexdigest(),
                  "file",str(path),flush=True)
            return list(map(int,C))
'''
(work/"coupled.py").write_text(source)
ns = {}
exec(compile(source,str(work/"coupled.py"),"exec"),ns)
print("workspace",work,"branch 0=(12345), branch 1=(1234)(56)",flush=True)
begin = time.monotonic()
patch = [[],[]]
for b in (0,1):
    patch[b] = ns["run"](b,5,8,14,patch[b],32,work)
for b in (0,1):
    remaining = (277-(time.monotonic()-begin))/(2-b)
    if remaining > 10:
        patch[b] = ns["run"](b,6,16,14,patch[b],remaining,work)
```
