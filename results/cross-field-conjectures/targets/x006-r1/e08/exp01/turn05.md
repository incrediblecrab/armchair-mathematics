```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from hashlib import sha256

C = list(dict.fromkeys(tuple(sign*x for x in c)
                       for sign in (1, -1) for c in product(range(3), repeat=3)))
A = C + sorted(set(product(range(-2, 3), repeat=3)) - set(C))
assert len(C) == 53 and len(A) == 125
gens = [(), (4,), (5,), (8,), (13,), (14,), (17,), (26,), (39,), (40,),
        (43,), (52,), (4,8), (4,14), (4,17), (4,23), (4,26), (4,43),
        (4,52), (5,17), (5,26), (8,39), (8,48), (13,17), (13,26), (13,52),
        (14,26), (17,39), (17,48), (26,39), (26,40), (39,43), (39,52),
        (40,52), (4,14,26), (39,43,5), (39,52,5), (39,52,14), (39,52,40),
        (39,52,43), (40,52,4), (40,52,7), (40,52,15), (40,52,16),
        (40,52,39), (40,52,42), (40,52,4,16)]
perms = [tuple(C.index(tuple(c[i] for i in p)) for c in C)
         for p in permutations(range(3))]
orbits = [sorted({tuple(p[k] for k in w) for p in perms}) for w in gens]
assert len(set(sum(orbits, []))) == sum(map(len, orbits)) == 165

# Exact componentwise comparison; all words evaluated here have length <= 5.
guard = sum(64 << (7*k) for k in range(12))
@lru_cache(None)
def pack(s):
    assert len(s) == 12 and all(-32 <= x < 32 for x in s)
    return sum((x+32) << (7*k) for k,x in enumerate(s))

# Build references directly from disjoint ownership masks and prefix sums.
@lru_cache(None)
def profiles(row):
    out = []
    for mask in range(1 << len(row)):
        d, q = [0,0], [0,0]
        total, own, repair = [0,0], [0,0], [0,0]
        for t,x in enumerate(row):
            mine = (mask >> t) & 1
            for k in (0,1):
                v = ((x>0)-(x<0)) * (abs(x)>k)
                total[k] += v
                own[k] += mine*v
                repair[k] = max(repair[k], -v if mine else v)
                d[k] = total[k] - 3*own[k]
                q[k] = d[k] - 3*repair[k]
            if max(q)>0:
                out.append(None)
                break
        else:
            out.append((d[0],q[0],d[1],q[1]))
    return out

@lru_cache(None)
def ref(w):
    rows = [profiles(tuple(C[c][i] for c in w)) for i in range(3)]
    full = (1 << len(w))-1
    states = set()
    for a,x in enumerate(rows[0]):
        if x is None:
            continue
        rem = full ^ a
        b = rem
        while True:
            y,z = rows[1][b],rows[2][rem ^ b]
            if y is not None and z is not None:
                states.add(x+y+z)
            if not b:
                break
            b = (b-1) & rem
    f = []
    for s in sorted(states):
        if not any(all(x<=y for x,y in zip(t,s)) for t in f):
            f.append(s)
    assert f
    return tuple(f)

# Only genuine one-step extensions of nondominated reference histories can
# witness an edge. Coordinates are (D,Q=D-3R) at unit level and high level.
def successors(w,c):
    states = set()
    for s in ref(w):
        for j in range(3):
            u = []
            for i,x in enumerate(c):
                for k in (0,1):
                    d,q = s[4*i+2*k:4*i+2*k+2]
                    v = ((x>0)-(x<0)) * (abs(x)>k)
                    delta = v * (1-3*(i==j))
                    e = max(0, -v if i==j else v)
                    u.extend((d+delta, min(q,d-3*e)+delta))
            if max(u[1::2])<=0:
                states.add(pack(tuple(u)))
    return sorted(states)

targets = {w: tuple(pack(s)+guard for s in ref(w)) for O in orbits for w in O}
def covers(S,T):
    for t in T:
        for s in S:
            if (t-s)&guard == guard:
                break
        else:
            return False
    return True

# Find every covered target orbit for each generator/column pair.
choices = []
for w in gens:
    row = []
    for c in A:
        S = successors(w,c)
        mask = sum(1<<j for j,O in enumerate(orbits)
                   if any(covers(S,targets[v]) for v in O))
        assert mask, ("uncovered edge, not a counterexample", w,c)
        row.append(mask)
    choices.append(row)

def kernel(mask):
    while True:
        bad = sum(1<<i for i in range(len(gens))
                  if mask>>i & 1 and any(not (m&mask) for m in choices[i]))
        if not bad:
            return mask
        mask ^= bad

best = (1<<len(gens))-1
for order in [range(1,len(gens)), reversed(range(1,len(gens))),
              sorted(range(1,len(gens)), key=lambda i:-len(orbits[i]))]:
    mask = (1<<len(gens))-1
    for i in order:
        if mask>>i & 1:
            trial = kernel(mask ^ (1<<i))
            if trial&1:
                mask = trial
    def cost(m):
        return sum(len(O) for j,O in enumerate(orbits) if m>>j & 1)
    if cost(mask)<cost(best):
        best = mask
kept = [i for i in range(len(gens)) if best>>i & 1]
words = sorted((w for i in kept for w in orbits[i]), key=lambda w:(len(w),w))
assert words[0] == ()

# Final labeled verification, without using symmetry for any transition.
digest = sha256()
witnesses = 0
for w in words:
    for c in A:
        S = successors(w,c)
        j = next(j for j,v in enumerate(words) if covers(S,targets[v]))
        digest.update(j.to_bytes(2,"little"))
        witnesses += len(targets[words[j]])
print("All 47 original generators cover a target on all 125 signed columns.")
print("Retained orbit generators:", [gens[i] for i in kept])
print("Labeled references:", len(words), "depth counts:", sorted(Counter(map(len,words)).items()))
print("Verified labeled edges:", len(words)*len(A), "target-state witnesses:", witnesses)
print("SHA256, first covered target index as uint16 little endian:", digest.hexdigest())
```
