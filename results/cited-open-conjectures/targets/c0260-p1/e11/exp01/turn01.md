```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
def edge(u, v):
    return min(u, v), max(u, v)

internal = set()
for i in range(5):
    j = (i + 1) % 5
    for s, t in ((1, 1), (2, 3), (3, 2)):
        internal.add(edge(4*i+s, 4*j+t))
    if i not in (0, 2):
        internal.update((4*i, 4*i+s) for s in (1, 2, 3))
ports = (1, 2, 3, 9, 10, 11)
E = sorted(internal) + [(p, 20+i) for i, p in enumerate(ports)]
assert len(E) == 30
near = [{j for j, f in enumerate(E) if j != i and set(e) & set(f)}
        for i, e in enumerate(E)]
def x(i, c):
    return 6*i+c+1

cnf = []
for i in range(30):
    cnf.append([x(i,c) for c in range(6)])
    cnf.extend([-x(i,c), -x(i,d)] for c,d in combinations(range(6), 2))
    two = set().union(*(near[j] for j in near[i]))
    for j in sorted((near[i] | two) - {i}):
        if j > i:
            cnf.extend([-x(i,c), -x(j,c)] for c in range(0 if j in near[i] else 2, 6))

def touch(word, p):
    return {int(word[i]) for i,e in enumerate(E[:24]) if p in e}
for name, word in (("cycle", "515313321000444301010210000111"),
                   ("spoke", "515415341000133401010310222222")):
    with Minisat22(bootstrap_with=cnf) as check:
        assert check.solve(assumptions=[x(i,int(c)) for i,c in enumerate(word)])
    assert all(2 not in touch(word,p) for p in ports)
    print(name, "terminal strong sets", [sorted(touch(word,p)-{0,1}) for p in ports],
          "sizes", [word.count(str(c)) for c in range(6)], flush=True)

# The five-cycle 0,4,1,2,3,0 and chords 02,13 color the seven nonbridge
# fragments of any lobe. At root 4 these give joins 0 and 1, and no
# internal 2 touches their terminals. Thus a bridge fragment with three
# inner joins all 2 extends for every twist. Strong colors can be renamed.
# Conversely, deleting the seven fragments bounds every lobe table above.
def presence(k, c):
    return 181+4*k+(c-2)
for k,p in enumerate(ports[3:]):
    for c in range(2,6):
        z = presence(k,c)
        v = [x(i,c) for i,e in enumerate(E[:24]) if p in e]
        assert len(v) == 2
        cnf.extend([[-h,z] for h in v] + [[-z]+v])

states = []
for c in range(6):
    others = [s for s in range(2,6) if s != c]
    for n in range(1 if c < 2 else 0, 3):
        states.extend((c, sum(1<<s for s in ss)) for ss in combinations(others,n))
maps = []
for w in permutations(range(2)):
    for s in permutations(range(2,6)):
        pi = w+s
        maps.append({(c,m): (pi[c], sum(1<<pi[d] for d in range(2,6) if m>>d&1))
                     for c,m in states})
unseen = set(product(states, repeat=3))
counts, orbits = Counter(), Counter()
gap_examples = []
print("local states", len(states), "ordered raw triples", len(unseen), flush=True)
with Minisat22(bootstrap_with=cnf) as sat:
    while unseen:
        r = unseen.pop()
        orbit = {tuple(f[z] for z in r) for f in maps}
        unseen.difference_update(orbit)
        a = []
        for k,(c,m) in enumerate(r):
            a.append(x(27+k,c))
            a.extend(presence(k,s) if m>>s&1 else -presence(k,s) for s in range(2,6))
        if any(sat.solve(assumptions=a+[x(i,s) for i in (24,25,26)])
               for s in range(2,6)):
            key = "extends_every_twist"
        elif sat.solve(assumptions=a):
            key = "upper_lower_gap"
            if len(gap_examples) < 4:
                gap_examples.append(r)
        else:
            key = "locally_impossible"
        counts[key] += len(orbit)
        orbits[key] += 1
        if sum(orbits.values()) % 500 == 0:
            print("progress", sum(orbits.values()), dict(counts), round(monotonic()-start,1), flush=True)
        if monotonic()-start > 260:
            break
print("unprocessed", len(unseen), "counts", dict(counts), "orbits", dict(orbits),
      "gap examples", gap_examples, "seconds", round(monotonic()-start,2))
```
