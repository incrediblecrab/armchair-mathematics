```python
from itertools import combinations, permutations, product
from math import perm
from time import monotonic
from pysat.solvers import Solver

def cycle_ok(w):
    n = len(w)
    return all(w[i] != w[(i+1) % n] and
               (w[i] == 0 or w[i] != w[(i+2) % n]) for i in range(n))

# Internal symbols: 0 = ordinary color 1, 1..4 = strong colors 2..5.
blocks = ((0,1,2), (0,1,0,2))
for a, b in product(blocks, repeat=2):
    assert cycle_ok(a) and cycle_ok(a+b)
print("All four ordered block seams pass; bases 6,7,8:",
      [next((i,j) for i in range(4) for j in range(3) if 3*i+4*j == n)
       for n in (6,7,8)], flush=True)

def matchings(n, remaining):
    if not remaining:
        yield ()
        return
    a, *rest = remaining
    yield from matchings(n, rest)
    for i,b in enumerate(rest):
        if b-a not in (1,n-1):
            for tail in matchings(n, rest[:i]+rest[i+1:]):
                yield ((a,b),)+tail

def orbit(n, ch):
    return {tuple(sorted(tuple(sorted(((k+s*a)%n,(k+s*b)%n))) for a,b in ch))
            for k in range(n) for s in (-1,1)}

def onehot(v):
    yield v
    for a,b in combinations(v,2):
        yield [-a,-b]

def experiment(n, ch, ports):
    t = len(ports)
    def w(i,c): return 1+5*(i%n)+c
    def x(i,c): return 1+5*i+c
    def gate(i,c): return 5*n+x(i,c)
    wc, bc = [], []
    for i in range(n):
        wc.extend(onehot([w(i,c) for c in range(5)]))
        for c in range(5):
            wc.append([-w(i,c),-w(i+1,c)])
            if c:
                wc.append([-w(i,c),-w(i+2,c)])
    for a,b in ch:
        for i,j,c in product((a-1,a),(b-1,b),range(1,5)):
            wc.append([-w(i,c),-w(j,c)])
    for i,v in enumerate(ports):
        bc.extend(onehot([x(i,c) for c in range(5)]))
        wc.append([-gate(i,0),w(v-1,0),w(v,0)])
        for c in range(1,5):
            wc.extend([[-gate(i,c),-w(e,c)] for e in (v-1,v)])
            if c > 1:
                bc.append([-x(i,c)] + [x(j,c-1) for j in range(i)])
    bc.append([x(i,c) for i in range(t) for c in range(1,5)])
    misses, rounds = [], 0
    with Solver(name='g4', bootstrap_with=wc) as words, \
         Solver(name='g4', bootstrap_with=bc) as boundary:
        if n%2 == 0:
            assert words.solve(assumptions=[gate(i,0) for i in range(t)]
                               + [w(i,0) for i in range(0,n,2)])
        while boundary.solve():
            bm = set(boundary.get_model())
            state = tuple(next(c for c in range(5) if x(i,c) in bm) for i in range(t))
            if not words.solve(assumptions=[gate(i,c) for i,c in enumerate(state)]):
                misses.append(state)
                boundary.add_clause([-x(i,c) for i,c in enumerate(state)])
                continue
            rounds += 1
            wm = set(words.get_model())
            word = tuple(next(c for c in range(5) if w(i,c) in wm) for i in range(n))
            assert cycle_ok(word)
            inc = [set((word[v-1],word[v]))-{0} for v in range(n)]
            assert all(inc[a].isdisjoint(inc[b]) for a,b in ch)
            assert all((len(inc[v]) == 1 if c == 0 else c not in inc[v])
                       for v,c in zip(ports,state))
            # Exclude precisely the boxes covered by this word and its color permutations.
            for p in permutations(range(1,5)):
                clause = [x(i,0) for i,v in enumerate(ports) if len(inc[v]) != 1]
                clause.extend(x(i,p[c-1]) for i,v in enumerate(ports) for c in inc[v])
                boundary.add_clause(clause)
    return misses, rounds

start = monotonic()
for n in range(3,11):
    seen = set()
    states = bad = reps = rounds = roots = 0
    for ch in matchings(n,list(range(n))):
        if ch in seen:
            continue
        orb = orbit(n,ch)
        seen.update(orb)
        used = {u for e in ch for u in e}
        ports = tuple(i for i in range(n) if i not in used)
        if not ports:
            continue
        reps += 1
        states += len(orb)*(5**len(ports)-1)
        if n%2 == 0:
            roots += len(orb)
        misses,r = experiment(n,ch,ports)
        rounds += r
        for state in misses:
            multiplicity = len(orb)*perm(4,len(set(state)-{0}))
            bad += multiplicity
            print("MISS", n, "chords",ch,"ports",ports,
                  "state (0=future, 1..4=ban strong 2..5)",state,
                  "labeled weight",multiplicity,flush=True)
    print("n",n,"chord reps with ports",reps,"labeled later states",states,
          "labeled misses",bad,"even rooted chord patterns passed",roots,
          "witness rounds",rounds,"elapsed",round(monotonic()-start,2),flush=True)
```
