```python
from pathlib import Path
import sys, time, pickle
from itertools import permutations, product, combinations
from collections import Counter

start = time.monotonic()
work = Path("/tmp/five-triples-xm_adcgv")
sys.path.insert(0, str(work))
from engine import *

with (work / "frontier.pkl").open("rb") as inp:
    old_stacks, _, rootwidth, _, _ = pickle.load(inp)
open_ids = sorted(i for i, stack in old_stacks.items() if stack)
del old_stacks

# Exact additional prune inside the original roots. On the central profiles
# {1,2}^5 write x=1+b. If their b-vectors shatter coordinates i,j, the
# original family shatters p=(1,1,1,1,1)+e_i+e_j: trace counts 0 and 2
# force b=0 and 1 respectively, while count 1 permits either b.
B = tuple(product(range(2), repeat=5))
idx = {x:i for i,x in enumerate(P)}
ci = [idx[tuple(1+v for v in b)] for b in B]
FULL32 = (1 << 32)-1
centralmask = sum(1 << i for i in ci)
pair_tests = [
    tuple(sum(1 << h for h,b in enumerate(B) if (b[i],b[j]) == pattern)
          for pattern in product(range(2), repeat=2))
    for i,j in combinations(range(5),2)
]
inc = []
conflict = []
for h,b in enumerate(B):
    x = P[ci[h]]
    inc.append(sum(1 << j for j,c in enumerate(B)
                   if not all(u<=v for u,v in zip(b,c))
                   and not all(v<=u for u,v in zip(b,c))))
    conflict.append(pack(np.all(coord <= x,axis=1) | np.all(coord >= x,axis=1)))

good = []
allcount = 0
def enumerate_central(C, avail):
    global allcount
    allcount += 1
    if not any(all(C & z for z in test) for test in pair_tests):
        good.append(C)
    while avail:
        bit = avail & -avail
        avail ^= bit
        h = bit.bit_length()-1
        enumerate_central(C | bit, avail & inc[h])
enumerate_central(0, FULL32)
assert allcount == 7581

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

group = []
for perm in permutations(range(5)):
    for flip in range(2):
        group.append(tuple(1 << B.index(tuple(b[k]^flip for k in perm)) for b in B))
def orbit(C):
    hh = list(bits(C))
    return {sum(g[h] for h in hh) for g in group}
def masks(C):
    forced = sum(1 << ci[h] for h in bits(C))
    allowed = ALL ^ centralmask
    for h in bits(C):
        allowed &= ~conflict[h]
    return allowed | forced, forced

todo_types = set(good)
survivors = {}
centerhist = Counter()
rephist = Counter()
while todo_types:
    C = min(todo_types)
    orb = orbit(C)
    assert orb <= todo_types
    todo_types -= orb
    m, forced = masks(C)
    v, f = width(m)
    centerhist[v] += len(orb)
    rephist[v] += 1
    if v > LIMIT:
        assert f & forced == forced
        for other in orb:
            survivors[other] = masks(other)

print("Central antichains:",allcount,"not shattering a binary pair:",len(good),
      "orbits:",sum(rephist.values()),flush=True)
print("Central-conditioned width histogram (width, orbits, labeled):",
      [(v,rephist[v],centerhist[v]) for v in sorted(rephist)],flush=True)
print("Central patterns surviving width:",len(survivors),
      "sizes:",sorted(Counter(c.bit_count() for c in survivors).items()),flush=True)

# Keep the original root labels. For each, quotient central patterns only
# by symmetries preserving that particular root mask.
H = []
for swap_pairs,s0,s1,flip in product(range(2),repeat=4):
    perm = [0,1,2,3,4]
    if s0: perm[0],perm[1] = perm[1],perm[0]
    if s1: perm[2],perm[3] = perm[3],perm[2]
    if swap_pairs: perm[:4] = perm[2:4]+perm[:2]
    lookup = np.array([idx[tuple(3-x[k] if flip else x[k] for k in perm)]
                       for x in P])
    cg = tuple(1 << B.index(tuple(b[k]^flip for k in perm)) for b in B)
    H.append((lookup,cg))

def branch(f, forced):
    best = None
    bestscore = float("inf")
    missing = []
    for p,traces in probes:
        opts = []
        score = 0.0
        for t,box in traces:
            hits = f & box
            if not hits:
                missing.append((p,t))
                break
            if not (forced & box):
                opts.append((t,box))
                score += penalty[hits.bit_count()]
        else:
            if not opts:
                return False, None
            if score < bestscore:
                bestscore, best = score, (p,opts)
    if best is None:
        certificate(f,missing)
        raise SystemExit
    return True,best

stacks = {}
for rid in open_ids:
    r = rootmask(roots[rid])
    ar = unpack(r)
    stab = [cg for lookup,cg in H if np.array_equal(ar,ar[lookup])]
    eligible = {c for c,(m,fc) in survivors.items() if not fc & ~r}
    tasks = []
    while eligible:
        c = min(eligible)
        hh = list(bits(c))
        eligible.difference_update(sum(g[h] for h in hh) for g in stab)
        m,fc = survivors[c]
        tasks.append((m & r,fc))
    if tasks:
        stacks[rid] = tasks

print("Compatible central subroots modulo original root stabilizers:",
      sum(map(len,stacks.values())),"over",len(stacks),"original roots",flush=True)
stats = Counter()
future = {}
# First pass on every conditioned root before spending time at depth.
pending = {rid:list(items) for rid,items in stacks.items()}
deadline = start + 245
for rid in sorted(pending,key=rootwidth.get):
    stack = pending[rid]
    while stack and time.monotonic() < deadline:
        m,fc = stack.pop()
        v,f = width(m)
        stats["conditioned_widths"] += 1
        if v <= LIMIT:
            stats["conditioned_width_prunes"] += 1
            continue
        assert f & fc == fc
        ok,best = branch(f,fc)
        if ok:
            future.setdefault(rid,[]).extend((c,fc) for c in children(m,best))
        else:
            stats["forced_shattering"] += 1

for rid,stack in pending.items():
    if stack:
        future.setdefault(rid,[]).extend(stack)
print("After conditioned-root pass:",dict(stats),"pending:",
      sum(map(len,future.values())),flush=True)

order = sorted(future,key=rootwidth.get)
while order and time.monotonic() < deadline:
    for rid in order:
        stack = future[rid]
        for j in range(96):
            if not stack or time.monotonic() >= deadline:
                break
            m,fc = stack.pop()
            v,f = width(m)
            stats["deeper_widths"] += 1
            if v <= LIMIT:
                stats["deeper_width_prunes"] += 1
                continue
            assert f & fc == fc
            ok,best = branch(f,fc)
            if ok:
                stack.extend((c,fc) for c in children(m,best))
            else:
                stats["forced_shattering"] += 1
    order = [rid for rid in order if future[rid]]

unresolved = sorted(rid for rid,stack in future.items() if stack)
print("Counts:",dict(stats),"closed original roots:",len(roots)-len(unresolved),
      "unresolved original root IDs:",unresolved,flush=True)
print("Pending central-conditioned nodes:",sum(map(len,future.values())),flush=True)
if unresolved:
    with (work / "central-frontier.pkl").open("wb") as out:
        pickle.dump((future,stats),out,protocol=5)
else:
    print("Exact maximum for five triples: 5005, attained by the complete sixth layer.")
```
