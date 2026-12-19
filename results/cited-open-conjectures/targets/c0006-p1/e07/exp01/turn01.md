```python
import itertools as it
import math
import random
import tempfile
import threading
import time
from pathlib import Path

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver

n = 27
V = range(n)
pairs = list(it.combinations(V, 2))
out = Path(tempfile.mkdtemp(prefix="mc3-ap12-"))
rng = random.Random(413)
print("Artifacts:", out, flush=True)

# Phase hints only. Neither SAT instance assumes a pentagon homomorphism.
def path_scores(words):
    w = np.asarray(words, dtype=np.int16)
    diff = (w[:, :, None] - w[:, None, :]) % 5
    blue = np.triu((diff != 1) & (diff != 4), 1)
    e = blue.astype(np.int32)
    for t in range(3, 13):
        if t % 2:
            s = e.cumsum(axis=2, dtype=np.int32)
        else:
            s = e[:, ::-1, :].cumsum(axis=1, dtype=np.int32)[:, ::-1, :]
        e = (s - e) * blue
    return e.sum(axis=(1, 2)).tolist()

seed24 = [0, 2]*5 + [4]*4 + [1, 4] + [3, 1]*4
profiles = sorted(set(it.permutations([5, 5, 5, 6, 6])))
profiles = [p for p in profiles if max(p[i]+p[(i+2)%5] for i in range(5)) <= 11]

def new_word():
    w = seed24[:]
    p = rng.choice(profiles)
    for a in range(5):
        for _ in range(p[a] - w.count(a)):
            w.insert(rng.randrange(len(w)+1), a)
    assert len(w) == n
    return w

def move(w):
    w = w[:]
    i, j = sorted(rng.sample(range(n), 2))
    op = rng.randrange(5)
    if op < 2:
        w[i], w[j] = w[j], w[i]
    elif op == 2:
        w.insert(i, w.pop(j))
    elif op == 3:
        w.insert(j, w.pop(i))
    else:
        w[i:j+1] = reversed(w[i:j+1])
    return w

pop = [new_word() for _ in range(48)]
scores = path_scores(pop)
b = min(range(len(pop)), key=scores.__getitem__)
best, word = scores[b], pop[b][:]
initial = best
tested = len(pop)
deadline = time.monotonic() +  trenta if False else time.monotonic() + 32
generation = 0
while best and time.monotonic() < deadline:
    trial = [move(w) for w in pop]
    vals = path_scores(trial)
    tested += len(vals)
    for i, val in enumerate(vals):
        if val < best:
            best, word = val, trial[i][:]
        temperature = (0.015, 0.07, 0.2, 0.6)[i % 4]
        if val <= scores[i] or rng.random() < ((1+scores[i])/(1+val))**(1/temperature):
            pop[i], scores[i] = trial[i], val
    generation += 1
    if generation % 35 == 0:
        for i in rng.sample(range(len(pop)), 12):
            pop[i], scores[i] = word[:], best
print("Phase search:", tested, "scores; initial best", initial,
      "final best", best, "word", ''.join(map(str, word)), flush=True)

def independent(red):
    tri = sum(red[i,j] and red[i,k] and red[j,k]
              for i,j,k in it.combinations(V, 3))
    # Enumerate ordered subsets directly, not via either interval DP.
    ranks = (0,11,1,10,2,9,3,8,4,7,5,6)
    blue = np.ones((n,n), dtype=bool)
    for (i,j), r in red.items():
        blue[i,j] = blue[j,i] = not r
    subsets = it.combinations(V, 12)
    total = hits = 0
    while batch := list(it.islice(subsets, 16384)):
        a = np.asarray(batch, dtype=np.uint8)
        ok = np.ones(len(a), dtype=bool)
        for i,j in zip(ranks, ranks[1:]):
            ok &= blue[a[:,i], a[:,j]]
        hits += int(ok.sum())
        total += len(a)
    assert total == math.comb(n,12)
    mask = sum(int(red[p]) << bit for bit,p in enumerate(pairs))
    return hex(mask), sum(red.values()), tri, hits, total

hint = {(i,j): (word[i]-word[j]) % 5 in (1,4) for i,j in pairs}
if best == 0:
    cert = independent(hint)
    print("Independently checked phase candidate:", cert, flush=True)
    assert cert[2:4] == (0,0)

def build(d):
    pool, f = IDPool(), CNF()
    var, add = pool.id, f.append
    one = var("true")
    add([one])
    r = {p: var(("red",)+p) for p in pairs}
    def edge(i,j):
        return r[min(i,j),max(i,j)]
    for i,j,k in it.combinations(V,3):
        add([-r[i,j],-r[i,k],-r[j,k]])
    for i in V:
        f.extend(CardEnc.atmost([edge(i,j) for j in V if i != j],
                                bound=11, vpool=pool, encoding=EncType.seqcounter).clauses)

    # F_t(i,j): on [i,j], an alternating blue path of t vertices
    # starts at i for even t, or at j for odd t. Its second vertex can skip.
    prv = {}
    for t in range(2,12):
        cur = {}
        for gap in range(t-1,n):
            for i in range(n-gap):
                j = i+gap
                z = cur[i,j] = var(("path",t,i,j))
                skip = (i,j-1) if t%2 == 0 else (i+1,j)
                child = (i+1,j) if t%2 == 0 else (i,j-1)
                if skip in cur:
                    add([-cur[skip],z])
                add([r[i,j],z] if t == 2 else [r[i,j],-prv[child],z])
        prv = cur
    for i,j in pairs:
        if j-i >= 11:
            add([r[i,j],-prv[i+1,j]])

    u,v,A,B = [[var((s,i)) for i in V] for s in ("u","v","A","B")]
    for anchor in (u,v):
        add(anchor)
        for i,j in pairs:
            add([-anchor[i],-anchor[j]])
    for i in V:
        add([-u[i],B[i]])
        add([-v[i],A[i]])
        add([-A[i],-B[i]])
    for i,j in pairs:
        e = r[i,j]
        for anchor,S in ((u,A),(v,B)):
            add([-S[i],-S[j],-e])
            for a,b in ((i,j),(j,i)):
                add([-anchor[a],-e,S[b]])
                add([-anchor[a],e,-S[b]])

    traversal = (1,12,2,11,3,10,4,9,5,8,6,7)
    for name,S,size in (("A",A,11),("B",B,d)):
        # P[i,k] means at least k members strictly before position i.
        P = {}
        def pref(i,k):
            if k == 0: return one
            if k > i: return -one
            return P[i,k]
        for i in V:
            for k in range(1,min(i+1,size+1)+1):
                z = P[i+1,k] = var(("prefix",name,i+1,k))
                a,b = pref(i,k),pref(i,k-1)
                add([-a,z]); add([-b,-S[i],z])
                add([-z,a,b]); add([-z,a,S[i]])
        add([pref(n,size)])
        add([-pref(n,size+1)])
        if size != 11: continue

        # Redundant propagation: in S union {x}, only edges incident
        # with x can block the particular ordered AP12 on these vertices.
        slot = {}
        for k in range(1,12):
            for y in range(k-1,n-11+k):
                z = slot[y,k] = var(("slot",name,y,k))
                add([-S[y],-pref(y,k-1),pref(y,k),z])
        for x in V:
            hits = {}
            for k in range(1,12):
                h = hits[k] = var(("hit",name,x,k))
                for y in range(k-1,n-11+k):
                    if x != y:
                        add([-h,-slot[y,k],edge(x,y)])
            for t in range(12):
                rank = t+1
                pos = traversal.index(rank)
                adj = [traversal[s] for s in (pos-1,pos+1) if 0 <= s < 12]
                add([S[x],-pref(x,t),pref(x,t+1)] +
                    [hits[z-int(z>rank)] for z in adj])
    return f,r,(u,v,A,B)

def check_rup(f,proof):
    # Ignoring deletions is sound for RUP. MiniSat performs only
    # assumption propagation here; it is never asked to solve.
    checked = 0
    with Solver(name="m22",bootstrap_with=f.clauses) as q:
        for line in proof:
            if line.startswith("d"): continue
            row = list(map(int,line.split()))
            if not row or row.pop() != 0:
                raise ValueError("Malformed proof")
            consistent,_ = q.propagate(assumptions=[-x for x in row])
            if consistent:
                return False,checked
            checked += 1
            if not row: return True,checked
            if not q.add_clause(row,no_return=False):
                return True,checked
    return False,checked

for d in (11,10):
    f,r,(u,v,A,B) = build(d)
    f.to_file(str(out / f"anchor-11-{d}.cnf"))
    deg = [sum(hint[min(i,j),max(i,j)] for j in V if i != j) for i in V]
    a,b = next((a,b) for a in V for b in V if a != b and deg[a]==11 and deg[b]==d
               and hint[min(a,b),max(a,b)])
    phases = [z if hint[p] else -z for p,z in r.items()]
    for arr,truth in ((u,[i==a for i in V]),(v,[i==b for i in V]),
                      (A,[i!=a and hint[min(i,a),max(i,a)] for i in V]),
                      (B,[i!=b and hint[min(i,b),max(i,b)] for i in V])):
        phases.extend(z if val else -z for z,val in zip(arr,truth))
    with Solver(name="g4",bootstrap_with=f.clauses,with_proof=True) as s:
        s.set_phases(phases)
        timer = threading.Timer(92,s.interrupt)
        timer.start()
        try:
            # Only pin colours if already independently certified as a witness.
            ans = s.solve_limited(assumptions=phases[:len(r)] if best==0 else [],
                                  expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print("Pair", (11,d), "variables", f.nv, "clauses",len(f.clauses),
              "result",ans,"statistics",s.accum_stats(),flush=True)
        if ans is True:
            pos = set(s.get_model())
            red = {p:z in pos for p,z in r.items()}
            cert = independent(red)
            ua = next(i for i in V if u[i] in pos)
            va = next(i for i in V if v[i] in pos)
            print("SAT certificate (mask, red edges, triangles, AP12, subsets):",
                  cert,"anchors (1-based)",(ua+1,va+1),flush=True)
            assert cert[2:4] == (0,0)
        elif ans is False:
            assert best != 0, "Formula excluded an independently certified witness"
            proof = s.get_proof()
            (out / f"anchor-11-{d}.drup").write_text("\n".join(proof)+"\n")
            print("Independent RUP check:",check_rup(f,proof),flush=True)
```
