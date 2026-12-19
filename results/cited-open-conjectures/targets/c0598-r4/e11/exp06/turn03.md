```python
from itertools import combinations, permutations
from collections import defaultdict
from pysat.solvers import Solver

C, A, B = tuple(range(6)), tuple(range(6,17)), tuple(range(17,32))
J, K = C+A, C+B
cycle = ["a1","b2","a3","b1","a2","b3"]
labels = cycle + [a+b for a,b in combinations("ab12345",2) if a+b not in cycle]
name = dict(zip(K,labels))
g = [0]*32
def add(i,j):
    g[i] |= 1<<j
    g[j] |= 1<<i
for i in C:
    add(i,(i+1)%6)
for i,m in zip(A,(42,82,100,73,896,1590,1307,1197,9298,5220,3145)):
    for j in range(i):
        if m>>j & 1:
            add(i,j)
for i,j in combinations(K,2):
    if set(name[i]).isdisjoint(name[j]):
        add(i,j)

def var(i,j):
    i,j = sorted((i,j))
    assert i in A and j in B
    return 1+15*(i-6)+j-17

p5 = tuple(combinations(range(5),2))
bad = defaultdict(set)
for p in permutations(range(6)):
    es = {tuple(sorted(e)) for e in zip(p,p[1:])}
    h = sum(1<<k for k,e in enumerate(p5) if e in es)
    bad[h].add(sum(1<<i for i in range(5) if (i,5) in es))
assert sum(map(len,bad.values())) == 360

stars = A+B
cuts = {x:set() for x in stars}
for seed,xs in ((J,B),(K,A)):
    for s in combinations(seed,5):
        epos = [k for k,v in enumerate(s) if v not in C]
        if not epos:
            continue
        fixed = 31 ^ sum(1<<k for k in epos)
        h = sum(((g[s[i]]>>s[j])&1)<<k for k,(i,j) in enumerate(p5))
        for m in bad.get(h,()):
            for x in xs:
                if any(((g[x]>>v)^(m>>k)) & 1 for k,v in enumerate(s) if fixed>>k&1):
                    continue
                cuts[x].add(tuple(sorted(-var(x,s[k]) if m>>k&1 else var(x,s[k])
                                         for k in epos)))

def star(x):
    return 166+x
solver = Solver(name="g4")
for x in stars:
    for c in sorted(cuts[x]):
        solver.add_clause([-star(x),*c])

T, U = (17,22,29), (0,5,13)
def closed(t):
    m = 0
    for v in t:
        m |= g[v] | 1<<v
    return m
assert all(closed(T)>>v & 1 for v in K)
assert all(closed(U)>>v & 1 for v in J)
Z = tuple(j for j in B if not (closed(U)>>j & 1))
assert Z == (17,23)

def pins(w,z,force):
    p = []
    if force:
        p.append(var(6,17))
    if w is not None:
        p.extend(-var(w,j) for j in T)
    if z is not None:
        p.append(-var(13,z))
    return p

def ok(xs,p):
    return solver.solve(assumptions=[star(x) for x in xs]+p)

print("row-only tests: KG triple can miss II vertex",
      [w for w in A if ok((w,),pins(w,None,False))])
for force in (False,True):
    print("forced",force,"no witness constraints",ok(stars,pins(None,None,force)))
    print("  KG triple alone: possible missed II vertices",
          [w for w in A if ok(stars,pins(w,None,force))])
    print("  II triple alone: possible missed KG vertices",
          [name[z] for z in Z if ok(stars,pins(None,z,force))])
    for z in Z:
        groups = defaultdict(list)
        for w in A:
            p = pins(w,z,force)
            if ok(stars,p):
                groups["survives singleton-side P6 constraints"].append(w)
                continue
            opts = []
            for seq in (stars,B+A,stars[::-1],(B+A)[::-1]):
                keep = set(stars)
                for x in seq:
                    if not ok(sorted(keep-{x}),p):
                        keep.remove(x)
                opts.append(tuple(sorted(keep)))
            key = min(opts,key=lambda k:(len(k),k))
            assert not ok(key,p)
            groups[key].append(w)
        print("  II witness",name[z],"; sufficient exact SAT star sets -> KG witnesses",
              dict(groups),flush=True)

# Print the tiny exceptional column domain directly, independently of SAT.
def star_masks(x, opposite):
    pos = {var(x,v):i for i,v in enumerate(opposite)}
    forbidden = set()
    for c in cuts[x]:
        defined = sum(1<<pos[abs(l)] for l in c)
        ones = sum(1<<pos[-l] for l in c if l<0)
        forbidden.add((defined,ones))
    return [m for m in range(1<<len(opposite))
            if all(m&d != ones for d,ones in forbidden)]
print("ab possible open neighborhoods on vertices 6..16:",
      [[v for i,v in enumerate(A) if m>>i&1] for m in star_masks(17,A)])
solver.delete()
```
