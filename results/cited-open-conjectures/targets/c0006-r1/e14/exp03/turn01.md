```python
from itertools import combinations, product
from collections import Counter
from threading import Timer
from time import monotonic
from math import comb
from hashlib import sha256
from pysat.solvers import Solver

start = monotonic()
n = 32
pairs = list(combinations(range(n), 2))
E = {p: i for i, p in enumerate(pairs, 1)}
F = []
nv = len(E)

def var():
    global nv
    nv += 1
    return nv

def edge(u, v):
    return E[min(u, v), max(u, v)]

# P2 and P3 witness strictly increasing red paths of exactly 2 and 3 edges.
P2 = {(i,j): var() for i,j in pairs if j-i >= 2}
P3 = {(i,j): var() for i,j in pairs if j-i >= 3}
for a,b,c in combinations(range(n), 3):
    F.append([-E[a,b], -E[b,c], P2[a,c]])
    if (a,b) in P2:
        F.append([-P2[a,b], -E[b,c], P3[a,c]])
    if (b,c) in P2:
        F.append([-E[a,b], -P2[b,c], P3[a,c]])
    for L,R in ((P2,P3), (P3,P2)):
        if (a,b) in L and (b,c) in R:
            F.append([-L[a,b], -R[b,c], -E[a,c]])

# W_t(i,j): an outside-in blue prefix of exactly t-1 edges is
# positioned so that blue ij would extend it. Never reverse the order.
prev = {}
for t in range(2, 7):
    cur = {}
    for i in range(n):
        for j in range(n-1, i, -1):
            p = (i-1,j) if t % 2 == 0 else (i,j+1)
            extend = p in E and (t == 2 or p in prev)
            if not extend and p not in cur:
                continue
            z = cur[i,j] = var()
            if p in cur:
                F.append([-cur[p], z])
            if extend:
                F.append(([E[p], z] if t == 2 else [-prev[p], E[p], z]))
            if t == 6:
                F.append([-z, E[i,j]])
    prev = cur

# A selected directed gap forces its endpoints red and forbids insertion
# anywhere on its open clockwise arc, including the wraparound arc.
arcs = {}
def arc(u, v):
    if (u,v) not in arcs:
        z = arcs[u,v] = var()
        F.append([-z, edge(u,v)])
        x = (u+1) % n
        while x != v:
            F.append([-z, -edge(u,x), -edge(x,v)])
            x = (x+1) % n
    return arcs[u,v]

marks = []
for bound in (27,32):
    M = [{x:var() for x in range(t, bound-4+t)} for t in range(5)]
    marks.append(M)
    for row in M:
        F.append(list(row.values()))
        F.extend([-u,-v] for u,v in combinations(row.values(),2))
    for t in range(5):
        for x,u in M[t].items():
            for y,v in M[(t+1)%5].items():
                if (x < y if t < 4 else y < x):
                    F.append([-u,-v,arc(x,y)])
                else:
                    F.append([-u,-v])
for ra in marks[0]:
    for rb in marks[1]:
        F.extend([-ra[x],-rb[x]] for x in ra.keys() & rb.keys())

print("combined CNF:", len(E), "edge bits;", nv, "total variables;",
      len(F), "clauses", flush=True)

def certificate(model):
    pos = set(v for v in model if v > 0)
    bits = ''.join('1' if E[p] in pos else '0' for p in pairs)
    r = [[False]*n for _ in range(n)]
    for (i,j), b in zip(pairs,bits):
        r[i][j] = r[j][i] = b == '1'
    mc = sum(r[a][b] and r[b][c] and r[c][d] and r[d][e] and
             r[e][f] and r[f][a]
             for a,b,c,d,e,f in combinations(range(n),6))
    ap = sum(not (r[a][g] or r[g][b] or r[b][f] or r[f][c] or
                  r[c][e] or r[e][d])
             for a,b,c,d,e,f,g in combinations(range(n),7))
    cycles = [[next(x for x,v in row.items() if v in pos) for row in M]
              for M in marks]
    assert set(cycles[0]).isdisjoint(cycles[1]) and max(cycles[0]) < 27
    for cyc in cycles:
        assert cyc == sorted(cyc)
        for u,v in zip(cyc,cyc[1:]+cyc[:1]):
            assert r[u][v]
            assert all(not (r[u][(u+h)%n] and r[(u+h)%n][v])
                       for h in range(1,(v-u)%n))
    print("hex, MSB first, lex pairs, 1=red:", f'{int(bits,2):0124x}')
    print("marked cycles (1-based):", [[x+1 for x in c] for c in cycles])
    print("red edges:", bits.count('1'), "red MC6:", mc, "/", comb(n,6),
          "blue AP7:", ap, "/", comb(n,7), flush=True)
    assert mc == ap == 0

def limited(s, assumptions, seconds, conflicts):
    s.conf_budget(conflicts)
    timer = Timer(seconds, s.interrupt)
    timer.start()
    try:
        return s.solve_limited(assumptions=assumptions, expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def check_unsat(s):
    proof = s.get_proof()
    digest = sha256()
    with Solver(name='m22', bootstrap_with=F) as ck:
        for i,line in enumerate(proof,1):
            digest.update((line+'\n').encode())
            if line.startswith('d'):
                continue
            nums = list(map(int,line.split()))
            assert nums[-1] == 0
            c = nums[:-1]
            ok,_ = ck.propagate(assumptions=[-v for v in c])
            if ok:
                print("proof not verified at line", i, flush=True)
                return
            if not c or not ck.add_clause(c,no_return=False):
                print("UNRESTRICTED UNSAT, checked RUP lines:", i,
                      "prefix SHA256:", digest.hexdigest(), flush=True)
                return
    print("proof ended without checked contradiction", flush=True)

oldbits = ("0000011111011111111111010000000011111111111111111000111111111111111110100000001110111111111111000010110111111111111111111111111111110100001001111111111111001001111111111111010010111111111110000101011111111000000101111111001010111111110101011111111000101111111000000111110001011111000000111000001010010111000101001010000000000")
assert len(oldbits) == comb(26,2)
old = {p:int(b) for p,b in zip(combinations(range(26),2),oldbits)}
def oldclique(a,b):
    return not any(old[p] for p in combinations(range(a,b),2))

def blocks(sizes):
    out = []
    for h,size in enumerate(sizes):
        out.extend([h]*size)
    return out

def clique_assumptions(sizes):
    lab = blocks(sizes)
    return [-E[i,j] for i,j in pairs if lab[i] == lab[j]]

def insertion(cut):
    ass, phase = [], []
    for (i,j),v in E.items():
        ii = None if cut <= i < cut+6 else i-6*(i>=cut+6)
        jj = None if cut <= j < cut+6 else j-6*(j>=cut+6)
        if ii is None and jj is None:
            ass.append(-v)
        elif ii is not None and jj is not None:
            ass.append(v if old[ii,jj] else -v)
        else:
            phase.append(v)
    return ass,ass+phase

def main():
    intervals = [i for i in range(21) if oldclique(i,i+6)]
    cuts = list(dict.fromkeys([c for i in intervals for c in (i+6,i)]
                              + list(range(27))))
    print("six-clique starts in 26-vertex phase seed (0-based):",intervals,
          flush=True)
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        s.set_phases(insertion(cuts[0])[1])
        ans = limited(s, [], 18, 60000)
        print("unrestricted first pass:", ans, s.accum_stats(), flush=True)
        if ans is True:
            certificate(s.get_model())
            return
        if ans is False:
            check_unsat(s)
            return

    # Assumptions here are only model-finding probes. No negative result
    # from these probes is used to infer an unrestricted Ramsey bound.
    stats = Counter()
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        for cut in cuts:
            ass,phase = insertion(cut)
            s.set_phases(phase)
            ans = limited(s,ass,1.8,12000)
            stats['fixed-old',str(ans)] += 1
            if ans is True:
                print("insertion at cut",cut)
                certificate(s.get_model())
                return
        print("insertion probes:",dict(stats),flush=True)

        # Lift every actual five-clique partition of the seed. Release the
        # exterior colours, retaining them only as branching preferences.
        profiles = {}
        for sz in product(range(2,7),repeat=5):
            if sum(sz) != 26:
                continue
            a = 0
            for b in sz:
                if not oldclique(a,a+b):
                    break
                a += b
            else:
                for h in range(6):
                    profiles.setdefault(sz[:h]+(6,)+sz[h:],sum(sz[:h]))
        print("lifted clique profiles:",list(profiles),flush=True)
        for a in (3,4,2,5,6):
            profiles.setdefault((a,6,6,6,6,8-a),a+6)
        for sz,cut in profiles.items():
            if monotonic()-start > 195:
                break
            ass = clique_assumptions(sz)
            prefs = {abs(v):v for v in insertion(cut)[1]}
            prefs.update({-v:v for v in ass})
            s.set_phases(list(prefs.values()))
            ans = limited(s,ass,5,30000)
            stats['clique-only',str(ans)] += 1
            if ans is True:
                print("clique profile",sz)
                certificate(s.get_model())
                return
        print("model-finding probes:",dict(stats),flush=True)

    # Fresh proof stream: no assumptions, including no clique profile.
    with Solver(name='g4', bootstrap_with=F, with_proof=True) as s:
        s.set_phases(insertion(cuts[0])[1])
        remaining = max(1,253-(monotonic()-start))
        ans = limited(s,[],remaining,2000000)
        print("unrestricted final pass:",ans,s.accum_stats(),flush=True)
        if ans is True:
            certificate(s.get_model())
        elif ans is False:
            check_unsat(s)
main()
```
