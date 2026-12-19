```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="four_color_profiles_"))
source = r'''
from functools import lru_cache, reduce
from itertools import combinations_with_replacement
from operator import or_, and_
from random import Random
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x -= b

@lru_cache(None)
def domain(prefix, color):
    return sum(1 << h for h in range(prefix + 1)
               if h & ~prefix == 0 and h & color == color)

def domains(colors):
    p, out = 0, []
    for c in colors:
        p |= c
        out.append(domain(p, c))
    return out

@lru_cache(32768)
def pull(W, c, k):
    return sum(1 << h for h in range(1 << k) if W >> (h | c) & 1)

@lru_cache(16384)
def choices(X):
    # All nonconstant-formula values under union and intersection, including
    # empty or universal values when a formula actually realizes them.
    joins = set()
    for x in X:
        joins |= {x} | {a | x for a in joins}
    lattice = set()
    for x in sorted(joins):
        lattice |= {x} | {a & x for a in lattice}
    split = [a for a in sorted(lattice) if a and not
             (a & ~reduce(or_, (x for x in X if a & ~x), 0))]
    return tuple(sorted(lattice)), tuple(split)

def sample_profile(colors, k, rng):
    D = domains(colors)
    n = len(colors)
    W, T = [0]*n, [0]*n
    W[-1] = D[-1] & ((1 << ((1 << k)-1))-1)
    T[-1] = pull(W[-1], colors[-1], k)
    for v in reversed(range(n-1)):
        X = tuple(sorted({t & D[v] for t in T[v+1:]}))
        vals, split = choices(X)
        if v == 0:
            W[v] = 1  # Eve may demand any individually winning first edge.
            assert W[v] in vals
        else:
            W[v] = rng.choice(split if split and rng.randrange(3) else vals)
        T[v] = pull(W[v], colors[v], k)
    return tuple(W)

def minimal(items):
    out = []
    for a in sorted(set(items), key=lambda x: (x.bit_count(), x)):
        if not any(a & b == b for b in out):
            out.append(a)
    return out

@lru_cache(32768)
def local_covers(W, later):
    if not W:
        return tuple((j,) for j in range(len(later)))
    supports = minimal(sum(1 << j for j,t in enumerate(later) if t >> h & 1)
                       for h in bits(W))
    assert 0 not in supports
    transversals = [0]
    for s in supports:
        new = []
        for a in transversals:
            if a & s:
                new.append(a)
            else:
                new.extend(a | (1 << j) for j in bits(s))
        transversals = minimal(new)
    return tuple(tuple(bits(a)) for a in transversals)

def expand(colors, W, k):
    T = [pull(a,c,k) for a,c in zip(W,colors)]
    return [tuple(tuple(v+1+j for j in C) for C in
                  local_covers(W[v], tuple(t & W[v] for t in T[v+1:])))
            for v in range(len(W)-1)] + [()]

def backward(colors, covers, k):
    # A row is Eve's choice of a cover, then Adam's choice of a member.
    # A singleton denotes a direct edge. The last vertex loops to itself.
    D = domains(colors)
    W = [0]*len(colors)
    W[-1] = D[-1] & ((1 << ((1 << k)-1))-1)
    for v in reversed(range(len(W)-1)):
        for h in bits(D[v]):
            if all(any(W[w] >> (h | colors[w]) & 1 for w in C)
                   for C in covers[v]):
                W[v] |= 1 << h
    return tuple(W)

def controller(colors, covers, W, k, m):
    # R[v,q,h] overapproximates reachable post-visit masks. A true guard
    # g[v,q,w,r] certifies that *every* such h can go to (w,r). Each cover
    # needs one certified pair. On a nonsingleton option the intermediate
    # edge preserves q; Adam chooses w and writes r on the edge to w.
    # Conversely any controller on the expanded DAG induces exactly such
    # pairs by composing its updates through the one-use option vertices.
    if not (W[0] >> colors[0] & 1):
        return False
    clauses, R, G = [], {}, {}
    N = 0
    for v, a in enumerate(W):
        for q in range(m):
            for h in bits(a):
                N += 1
                R[v,q,h] = N
    clauses.append([R[0,0,colors[0]]])
    for v, row in enumerate(covers[:-1]):
        dest = sorted(set(w for C in row for w in C))
        for q in range(m):
            for w in dest:
                for r in range(m):
                    N += 1
                    G[v,q,w,r] = N
                    for h in bits(W[v]):
                        t = R.get((w,r,h | colors[w]))
                        cl = [-N, -R[v,q,h]]
                        clauses.append(cl if t is None else cl+[t])
            for C in row:
                clauses.append([G[v,q,w,r] for w in C for r in range(m)])
    with Solver(name='g4', bootstrap_with=clauses) as s:
        if not s.solve():
            return False
        yes = {x for x in s.get_model() if x > 0}
    # Independent forward replay on ordinary masks, without consulting R.
    seen = [[set() for _ in range(m)] for _ in W]
    seen[0][0].add(colors[0])
    for v, row in enumerate(covers):
        for q in range(m):
            H = seen[v][q]
            assert all(h != (1 << k)-1 and W[v] >> h & 1 for h in H)
            if H:
                for C in row:
                    w,r = next((w,r) for w in C for r in range(m)
                               if G[v,q,w,r] in yes)
                    seen[w][r].update(h | colors[w] for h in H)
    return True

def schedule():
    words = []
    def rec(word, counts):
        if len(word) == 8:
            words.append(tuple(word))
            return
        for j in range(min(len(counts)+1,4)):
            if j == len(counts):
                rec(word+[1<<j],counts+[1])
            elif counts[j] < 2:
                z = counts.copy()
                z[j] += 1
                rec(word+[1<<j],z)
    rec([],[])
    orders = []
    for word in words:
        live = [(reduce(or_,word[:g],0) & reduce(or_,word[g:],0)).bit_count()
                for g in range(9)]
        for gaps in combinations_with_replacement(range(9),4):
            seq = [0]
            for g in range(9):
                seq.extend([0]*gaps.count(g))
                if g < 8:
                    seq.append(word[g])
            seq.append(0)
            priority = min(live[g] for g in gaps) >= 2 and max(live[g] for g in gaps) >= 3
            orders.append((priority,tuple(seq)))
    assert len(orders) == 51975
    Random(4021301).shuffle(orders)
    orders.sort(key=lambda x: not x[0])
    return orders
'''
module = work / "experiment.py"
module.write_text(source)
exec(compile(source, str(module), "exec"))

import hashlib, json, time
from collections import Counter

# Positive control: the five-color subgame retaining the six distinguishing
# histories. Check the original rows before testing their profile expansion.
c5 = (0,1,2,4,8,0,16,0,0,8,0,16,0,4,2,1,0)
edges5 = [(1,2),(3,),(3,4),(5,),(5,),(6,9),(7,),(8,9),(13,),
          (10,),(11,14,15),(12,),(13,14),(15,),(16,),(16,),()]
a5 = [((tuple(e)),) if v in (7,12) else tuple((w,) for w in e)
      for v,e in enumerate(edges5)]
W5 = backward(c5,a5,5)
B5 = expand(c5,W5,5)
assert backward(c5,B5,5) == W5
control = (controller(c5,a5,W5,5,2), controller(c5,a5,W5,5,3),
           controller(c5,B5,W5,5,2))
assert control == (False,True,False)
print("five-color control (original 2, original 3, saturated 2):", control, flush=True)

# The log does not identify its 13 timeout orders or supply their profiles.
# Schedule all 51,975 interleavings instead, prioritizing central merges.
orders = schedule()
out = work / "profiles.jsonl"
counts = Counter()
best = None
digest = hashlib.sha256()
start = time.monotonic()
print("private run directory:", work, "priority orders:", sum(x for x,_ in orders), flush=True)
with out.open("w") as f:
    for i,(priority,c) in enumerate(orders):
        W = sample_profile(c,4,Random(51000019+i))
        B = expand(c,W,4)
        assert backward(c,B,4) == W
        two = controller(c,B,W,4,2)
        one = controller(c,B,W,4,1) if two else False
        m = 1 if one else 2 if two else 3  # 3 here means lower bound only.
        multi = sum(len(C)>1 for row in B for C in row)
        counts[priority,m] += 1
        record = [i,c,W,m,multi]
        line = json.dumps(record,separators=(',',':'))+'\n'
        f.write(line)
        digest.update(line.encode())
        if best is None or (m,multi) > best[0]:
            best = ((m,multi),record)
        if not two:
            print("CANDIDATE [schedule index, color bits, W bitsets, lower bound, non-singletons]:",
                  record, flush=True)
            print("covers:",B,flush=True)
            break
        if time.monotonic()-start > 185:
            break
print("completed prefix:",i+1,"counts (priority, memory):",sorted(counts.items()))
print("most demanding recorded profile:",best[1])
print("exact profile ledger SHA256:",digest.hexdigest(),"elapsed:",round(time.monotonic()-start,1))
```
