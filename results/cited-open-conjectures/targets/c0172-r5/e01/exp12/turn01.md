```python
from itertools import combinations, product
from collections import Counter

# Test whether small sets of interface entries suffice inductively.
# Triangle entry: prescribed rainbow ports; all three ports see >=3
# in the patch, counting the two port edges. Punctured entry: prescribed
# distinct edge ports; both see a prescribed third color strictly inside.
def block(kind, puncture):
    n = 4 if kind == "T" else 6
    edges = {e for e in combinations(range(n), 2)
             if kind == "T" or e[1] - e[0] != 3}
    faces = [f for f in combinations(range(n), 3)
             if all(e in edges for e in combinations(f, 2))]
    dead = {2} if puncture else set()
    live = tuple(v for v in range(n) if v not in dead)
    adj = {v: {u for u in live if tuple(sorted((u,v))) in edges} for v in live}
    ports = (0,1) if puncture else (0,1,2)
    slots = [tuple(v for v in f if v not in dead)
             for f in faces if f != (0,1,2)]
    return live, adj, ports, slots

def wheel():
    live = tuple(range(6))
    adj = {0:set(range(1,6))}
    for i in range(5):
        adj[i+1] = {0,(i+1)%5+1,(i-1)%5+1}
    return live, adj, (), [(0,i+1,(i+1)%5+1) for i in range(5)]

def check(data, goal, sizes=None):
    live, adj, ports, slots = data
    fixed = dict(zip(ports, range(len(ports)))) if ports else {0:0}
    free = [v for v in live if v not in fixed]
    bad, counts = [], []
    for h in range(1<<len(slots)):
        if sizes is not None and h.bit_count() not in sizes:
            continue
        selected = [s for i,s in enumerate(slots) if h>>i & 1]
        tri = [s for s in selected if len(s)==3]
        edge = [s for s in selected if len(s)==2]
        covered = set().union(*tri)
        touched = set().union(*selected)
        tally = 0
        for vals in product(range(4), repeat=len(free)):
            c = fixed | dict(zip(free, vals))
            if any(len({c[v] for v in s}) != len(s) for s in selected):
                continue
            base = {v:sum(1<<a for a in {c[u] for u in adj[v]}) for v in live}
            # Interior contributions from different child slots are disjoint.
            for supplies in product(*[set(range(4))-{c[u],c[v]} for u,v in edge]):
                masks = base.copy()
                for s,a in zip(edge,supplies):
                    for v in s:
                        masks[v] |= 1<<a
                if any(v not in covered and
                       not (goal=="edge" and v in ports) and
                       masks[v].bit_count() < min(3,len(adj[v])+int(v in touched))
                       for v in live):
                    continue
                # Color 2 is absent from both prescribed edge endpoints.
                if goal=="edge" and any(not (masks[v] & 4) for v in ports):
                    continue
                tally += 1
                break
        counts.append(tally)
        if not tally:
            bad.append(h)
    return len(counts),bad,(min(counts),max(counts))

for typ in ["T","O"]:
    for puncture in [False,True]:
        data = block(typ,puncture)
        print(typ,"edge" if puncture else "triangle","slots",data[-1],
              "tested, missing, witness range",
              check(data,"edge" if puncture else "triangle"))
print("wheel (assuming triangle entries), tested, missing, witness range",
      check(wheel(),"root",{3}))
```
