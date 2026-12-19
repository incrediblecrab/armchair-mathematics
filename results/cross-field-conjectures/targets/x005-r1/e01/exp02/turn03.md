```python
from itertools import permutations
from collections import Counter

# Diagnose the failed signature: which subsets of its own requirements
# already contradict one another? Use all 24 orders, since a subset need
# not have the symmetry of the full signature.
H = (5, 9, 6, 10)
pos = (1, 2, 4, 8, 6, 10, 12)
neg = (3, 5, 9, 14)
groups = pos + neg
names = tuple(("safe" if B in pos else "unsafe") +
              "{" + ",".join(str(i) for i in range(4) if B >> i & 1) + "}"
              for B in groups)
width = len(groups)
full = (1 << width) - 1
goal = (1 << len(pos)) - 1

# Bit width*T+i is the safety value for suffix mask T and groups[i].
sink = sum(1 << (width*T+i) for T in range(16) for i,B in enumerate(groups)
           if all((T | h) != 15 for r,h in enumerate(H) if B >> r & 1))
hi = {c: sum(full << (width*T) for T in range(16) if T & c)
      for c in (1, 2, 4, 8)}

def lattice(generators):
    # All AND/OR expressions on these exits; no nullary gates. Each new
    # value is eventually paired with every earlier value, exactly once.
    seen = set(generators)
    queue = list(seen)
    for i, a in enumerate(queue):
        for j in range(i):
            b = queue[j]
            for z in (a & b, a | b):
                if z not in seen:
                    seen.add(z)
                    queue.append(z)
    return seen

def entry_inputs(order):
    inputs = set()
    def rec(i, kids):
        if i < 0:
            inputs.add(tuple(sorted({v & full for v in kids})))
            return
        c = 1 << (order[i]-1)
        lifted = [v & hi[c] for v in kids]
        for v in lattice(z | (z >> (width*c)) for z in lifted):
            rec(i-1, (v,) + kids)
    rec(3, (sink,))
    return inputs

all_inputs = set()
for p in permutations((1, 2, 3, 4)):
    all_inputs.update(entry_inputs(p))
profiles = set()
for xs in all_inputs:
    profiles.update(lattice(xs))

# A profile agrees with the full specification exactly on the bits of a.
agreements = {full ^ (v ^ goal) for v in profiles}
feasible = {m for m in range(full+1) if any(m & a == m for a in agreements)}
cores = [m for m in range(1,full+1) if m not in feasible
         and all((m ^ (1 << j)) in feasible for j in range(width) if m >> j & 1)]
print("distinct projected root input sets:", len(all_inputs))
print("distinct realizable projected profiles:", len(profiles))
print("histogram by number of requirements matched:", sorted(Counter(
      a.bit_count() for a in agreements).items()))
print("minimal infeasible cores by size:", sorted(Counter(
      m.bit_count() for m in cores).items()))
for m in cores:
    if m.bit_count() == min(c.bit_count() for c in cores):
        print("smallest core:", " ".join(names[j] for j in range(width) if m >> j & 1))
print("exact signature realizable:", goal in profiles)
```
