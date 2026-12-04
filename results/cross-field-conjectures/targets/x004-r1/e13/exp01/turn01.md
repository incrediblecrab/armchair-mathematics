```python
import itertools as it
import math
import pickle
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="irr10_"))
print("work directory:", work, flush=True)

def subwords(length):
    # Consecutive used cuts have distance exactly 1 or at least 2.
    # A representative distance of 2 suffices ONLY for word closure and
    # report adjacency. Actual gap lengths are retained in the embedding count.
    result = []
    for k in range(1, length // 2 + 1):
        for gaps in it.product((1, 2), repeat=k-1):
            cuts = [0]
            for g in gaps:
                cuts.append(cuts[-1] + g)
            ident = tuple(range(cuts[-1] + 2))
            buckets = defaultdict(list)
            for half in it.product(range(k), repeat=length//2):
                p = list(ident)
                for c in half:
                    j = cuts[c]
                    p[j], p[j+1] = p[j+1], p[j]
                buckets[tuple(p)].append(half)
            for bucket in buckets.values():
                for a, b in it.product(bucket, repeat=2):
                    w = a + b[::-1]
                    if len(set(w)) != k:
                        continue
                    p = list(ident)
                    path = [ident]
                    for c in w:
                        j = cuts[c]
                        p[j], p[j+1] = p[j+1], p[j]
                        path.append(tuple(p))
                    assert path[-1] == ident
                    result.append((gaps, w, tuple(path)))
    return result

def adjacent(a, b):
    d = [j for j in range(len(a)) if a[j] != b[j]]
    return len(d) == 2 and d[1] == d[0]+1 and a[d[0]] == b[d[1]]

def rotations(x):
    return [x[j:] + x[:j] for j in range(len(x))]

def placements(gaps):
    return math.comb(11-len(gaps), 1+gaps.count(2))

data = {}
for s in (2, 4):
    l = 10-s
    small, large = subwords(s), subwords(l)
    schedules = set()
    for where in it.combinations(range(10), s):
        schedules.add(min(rotations(tuple(int(j not in where) for j in range(10)))))
    seen = set()
    ledger = Counter()
    retained = []
    for sch in sorted(schedules):
        stab = [j for j in range(10) if sch[j:]+sch[:j] == sch]
        for (g0,w0,p0), (g1,w1,p1) in it.product(small, large):
            disconnected = 2 in g0 or 2 in g1
            u = v = 0
            word, states = [], []
            for side in sch:
                states.append((p0[u],p1[v]))
                if side == 0:
                    word.append(w0[u])
                    u += 1
                else:
                    word.append(8+w1[v])
                    v += 1
            if len(set(states)) != 10:
                continue
            word = tuple(word)
            key = (g0,g1,min(word[j:]+word[:j] for j in stab))
            if key in seen:
                continue
            seen.add(key)
            emb = placements(g0)*placements(g1)
            ledger[disconnected,"simple shapes"] += 1
            ledger[disconnected,"simple embeddings per assignment"] += emb
            # At the start of a fixed-opponent run, a later report cannot
            # already be adjacent: it will strictly outperform the chosen step.
            bad = False
            for j in range(10):
                h = 1
                while h < 10 and sch[(j+h)%10] == sch[j]:
                    h += 1
                    if adjacent(states[j][sch[j]], states[(j+h)%10][sch[j]]):
                        bad = True
                        break
                if bad:
                    break
            if bad:
                continue
            ledger[disconnected,"after menu shortcut: shapes"] += 1
            ledger[disconnected,"after menu shortcut: embeddings per assignment"] += emb
            if disconnected:
                retained.append((g0,g1,word))
    data[s] = retained
    print("split", (s,l), "subword counts", (len(small),len(large)),
          "cyclic schedules", len(schedules), flush=True)
    for k,v in sorted(ledger.items()):
        print("disconnected" if k[0] else "contiguous", k[1], v)
with (work/"shapes.pkl").open("wb") as f:
    pickle.dump(data, f)
print("Saved disconnected simple shapes passing the exact menu shortcut.",
      "Codes 0..3 index short-mover cuts; 8..11 index long-mover cuts.",
      "Both mover assignments still require RR checks.")
```
