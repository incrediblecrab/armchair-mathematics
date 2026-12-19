```python
from itertools import combinations
from collections import Counter
from pysat.solvers import Solver

# A selected variable denotes an endpoint constraint, not a particular embedding.
# Separate page variables witness that all selected paths can be drawn together.
n = 12
seed = [(0, 0, 3, 1), (0, 0, 6, 3), (1, 3, 9, 3)]
def cross(a, b, c, d):
    return a < c < b < d or c < a < d < b

paths = {}
pages = {}
for a, b in combinations(range(n), 2):
    if b-a in (1, 11):
        continue  # lengths 1,3 are automatic on rim edges; length 2 makes a triangle
    opts = [s for s in (0, 1)
            if not any(t == s and cross(a,b,c,d) for t,c,d,L in seed)]
    for L in (1,2,3):
        if opts and not any((a,b,L) == (c,d,K) for _,c,d,K in seed):
            p = len(paths)+1
            paths[p] = a,b,L
            pages[p] = opts

# Enumerate all short odd cycles on the weighted core, including two distinct
# parallel paths. Every expanded simple cycle contracts to such a core cycle.
adj = [[] for _ in range(n)]
def edge(a,b,L,p):
    adj[a].append((b,L,p))
    adj[b].append((a,L,p))
for a in range(n):
    edge(a,(a+1)%n,1,0)
for _,a,b,L in seed:
    edge(a,b,L,0)
for p,(a,b,L) in paths.items():
    edge(a,b,L,p)
conflicts = set()
def walk(root,u,seen,length,ids):
    for v,L,p in adj[u]:
        z = length+L
        if v == root and ids and z in (3,5):
            conflicts.add(frozenset(i for i in (*ids,p) if i))
        elif z <= 4 and v > root and not (seen >> v & 1):
            walk(root,v,seen | 1<<v,z,(*ids,p))
for a in range(n):
    walk(a,a,1<<a,0,())
assert frozenset() not in conflicts
live = [p for p in paths if frozenset([p]) not in conflicts]
live_set = set(live)
minimal = [c for c in conflicts if c <= live_set and
           not any(c - set(t) in conflicts for k in range(1,len(c))
                   for t in combinations(c,k))]
cnf = [[-p for p in sorted(c)] for c in minimal]
top = len(paths)
pagevar = {}
for p in live:
    row = []
    for s in pages[p]:
        top += 1
        pagevar[p,s] = top
        row.append(top)
        cnf.append([-top,p])
    cnf.append([-p,*row])
    if len(row) == 2:
        cnf.append([-row[0],-row[1]])
for p,q in combinations(live,2):
    if cross(*paths[p][:2],*paths[q][:2]):
        for s in set(pages[p]) & set(pages[q]):
            cnf.append([-pagevar[p,s],-pagevar[q,s]])
print("independent rim states",sum(1 for m in range(1<<n)
      if not (m & ((m<<1 & 4095) | m>>11))))
print("individually legal path constraints by length",
      sorted(Counter(paths[p][2] for p in live).items()),
      "minimal short-cycle conflicts by size",sorted(Counter(map(len,minimal)).items()),
      flush=True)

def accepts(x,y,L):
    h = (x & y).bit_count()
    return (h == 0, h >= 1, h <= 1)[L-1]

# Each color in a verified assignment gives unit mass to its independent rim
# trace. Normalize the ordered first edge by a palette automorphism.
def laws(palette, first, second):
    nxt = {x:[y for y in palette if not x&y] for x in palette}
    out = {}
    count = 0
    def rec(xs):
        nonlocal count
        i = len(xs)
        if i == n:
            if xs[-1] & xs[0]:
                return
            assert all(accepts(xs[a],xs[b],L) for _,a,b,L in seed)
            count += 1
            bad = sum(1<<p for p in live if not accepts(xs[paths[p][0]],
                                                       xs[paths[p][1]],paths[p][2]))
            if bad not in out:
                out[bad] = tuple(xs)
            return
        for y in nxt[xs[-1]]:
            if any(not accepts(xs[a],y,L) for _,a,b,L in seed if b==i):
                continue
            rec(xs+[y])
    rec([first,second])
    return count,out

def test(family, palette, first, second):
    count,lut = laws(palette,first,second)
    masks = sorted(lut,key=lambda x:(x.bit_count(),x))
    minimal_masks = []
    for m in masks:
        if not any((m & t) == t for t in minimal_masks):
            minimal_masks.append(m)
    clauses = [[p for p in live if m>>p&1] for m in minimal_masks]
    print(family,"normalized laws",count,"distinct failure profiles",len(lut),
          "inclusion-minimal",len(clauses),flush=True)
    with Solver(name='g4',bootstrap_with=cnf+clauses) as sol:
        sol.conf_budget(80000)
        ans = sol.solve_limited()
        print(family,"exists qualifying graph avoiding EVERY law:",ans,
              "conflicts",sol.accum_stats()['conflicts'],flush=True)
        if ans:
            model = set(sol.get_model())
            sel = sum(1<<p for p in live if p in model)
            for p in reversed(live):
                if sel>>p&1 and all((sel ^ (1<<p)) & m for m in minimal_masks):
                    sel ^= 1<<p
            g = [(s,*paths[p]) for p in live if sel>>p&1
                 for s in pages[p] if pagevar[p,s] in model]
            print("minimal obstruction to this palette only; extra (page,u,v,length):",g,
                  flush=True)
        elif ans is False:
            xs = lut[masks[0]]
            traces = [sum(1<<i for i,x in enumerate(xs) if x>>j&1) for j in range(5)]
            print("example exact seed law, five unit-mass trace masks:",traces)
        return ans

c5 = [5,10,20,9,18]
r = test("C5",c5,5,10)
if r is not False:
    test("(5:2)",[m for m in range(32) if m.bit_count()==2],3,12)
```
