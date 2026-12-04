```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Minicard

# Refine the previous common-miss-cap-2 test: count actual anchor
# vertices, not distinct neighborhood patterns. Also enforce two witness
# obligations simultaneously. No clique size is bounded.
start = monotonic()
deadline = start + 245

def code(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(t)) for t in zip(p,p[1:])}
    for na in range(3):
        q = 6-na
        if na == 2 and (4,5) not in E:
            continue
        h = code((i,j) for i,j in E if j < q)
        bad[na][h].add(tuple(sorted(sum(1<<i for i in range(q) if (i,j) in E)
                                    for j in range(q,6))))

E3 = list(combinations(range(3),2))
P3 = list(permutations(range(3)))

def permute(s,f,p):
    def tr(t):
        return sum(((t>>v)&1)<<i for i,v in enumerate(p))
    return (sum(1<<tr(t) for t in range(8) if s>>t&1),
            sum(((f>>E3.index(tuple(sorted((p[i],p[j])))))&1)<<j
                for j,(i,j) in enumerate(E3)))

# If t anchor vertices miss all three guards, the numbers missing
# precisely each specific pair are all 2-t. Thus only three support
# patterns on row types 000,001,010,100 are possible.
rare = (0,1,2,4)
states = {(s,f) for s in range(256) for f in range(8)
          if tuple((s>>t)&1 for t in rare) in
          ((0,1,1,1),(1,1,1,1),(1,0,0,0))}
orbits = {sf:min(permute(*sf,p) for p in P3) for sf in states}

@lru_cache(None)
def expand(I,t):
    return sum(((t>>j)&1)<<i for j,i in enumerate(I))

def layout(kind,f,h):
    if kind == "single":
        # Guards x,y; two new D witnesses, retaining z in D.
        sides = (0,1,2,2,2)
        ext, match = (), ()
        obs = ((0,1,3,4),)
    elif kind == "double":
        # Also demand the witness for x,z on the same anchor A.
        sides = (0,1,2,2,2,1,1)
        ext = ((3,5),(3,6),(4,5),(4,6))
        match = ()
        obs = ((0,1,3,4),(0,2,5,6))
    else:
        # Guards x,a; new u,v in C and w,t in D.
        sides = (0,1,2,1,1,2,2)
        ext = ((1,5),(1,6),(2,3),(2,4))
        match = ((3,5),(4,6))
        obs = ()
    E = ({(i,j) for i,j in combinations(range(len(sides)),2) if sides[i]==sides[j]}
         | {ij for j,ij in enumerate(E3) if f>>j&1} | set(match)
         | {ij for j,ij in enumerate(ext) if h>>j&1})
    return sides,E,obs

def representative_flags(kind):
    if kind == "single":
        return [0]
    if kind == "anchor":
        return [h for h in range(16) if h <= ((h&5)<<1 | (h&10)>>1)]
    def perm(h,a,b):
        return sum(((h>>(2*(i^a)+(j^b)))&1)<<(2*i+j)
                   for i in range(2) for j in range(2))
    return [h for h in range(16)
            if h == min(perm(h,a,b) for a in range(2) for b in range(2))]

def instance(kind,f,h,live,all_targets):
    sides,E,obs = layout(kind,f,h)
    n = len(sides)
    V = range(n)
    def edge(i,j):
        return tuple(sorted((i,j))) in E
    def proj(I):
        return code((a,b) for a,b in combinations(range(len(I)),2) if edge(I[a],I[b]))
    rows = list(range(1<<n))
    for na in (0,1):
        for I in combinations(V,6-na):
            pr = bad[na].get(proj(I))
            if not pr:
                continue
            if na == 0:
                return None
            mask = sum(1<<v for v in I)
            no = {expand(I,t) for t, in pr}
            rows = [r for r in rows if r&mask not in no]

    sol = Minicard()
    top = 2*len(rows)
    def var():
        nonlocal top
        top += 1
        return top
    rowid = {r:2*j+1 for j,r in enumerate(rows)}
    # Represent multiplicity 0,1,2. Truncation at two preserves every
    # pair total of two, every support, and every required private row.
    for j in rowid.values():
        sol.add_clause([-j-1,j])
    cache = {}
    def present(yes,no):
        key = yes,no
        if key not in cache:
            v = cache[key] = var()
            terms = [j for r,j in rowid.items() if r&yes==yes and not r&no]
            sol.add_clause([-v]+terms)
            for j in terms:
                sol.add_clause([v,-j])
        return cache[key]
    for I in combinations(V,4):
        mask = expand(I,15)
        for t,u in bad[2].get(proj(I),()):
            a,b = expand(I,t),expand(I,u)
            assert a!=b
            sol.add_clause([-present(a,mask^a),-present(b,mask^b)])

    cross = [(i,j) for i,j in combinations(V,2) if sides[i]!=sides[j]]
    for i,j in cross:
        ij = (1<<i)|(1<<j)
        L = [k+d for r,k in rowid.items() if not r&ij for d in (0,1)]
        if len(L)<2:
            sol.delete()
            return None
        sol.add_atmost(L,2)
        sol.add_atmost([-v for v in L],len(L)-2)

    for i,j,u,v in obs:
        ij = (1<<i)|(1<<j)
        sol.add_clause([present(1<<u,ij|(1<<v))])
        sol.add_clause([present(1<<v,ij|(1<<u))])

    if all_targets:
        # Witness names need not be distinct from previously retained
        # names in their clique. Permit identification precisely when
        # the named neighborhoods cannot distinguish the two.
        eq = {}
        for u,v in combinations(V,2):
            if sides[u]!=sides[v]:
                continue
            q = eq[u,v] = var()
            if any(edge(i,u)!=edge(i,v) for i in V if sides[i]!=sides[u]):
                sol.add_clause([-q])
            sol.add_clause([-q,-present(1<<u,1<<v)])
            sol.add_clause([-q,-present(1<<v,1<<u)])

        def cap2(Z,prefix):
            for I in combinations(Z,3):
                sol.add_clause(prefix+[eq[t] for t in combinations(I,2)])

        for i,j in cross:
            ij = (1<<i)|(1<<j)
            Z = [z for z in V if sides[z] not in (sides[i],sides[j])
                 and not edge(i,z) and not edge(j,z)]
            cap2(Z,[])
            for z in Z:
                # The two missed A vertices and two missed Z vertices
                # form exactly a matching across the two cliques.
                sol.add_clause([present(0,ij|(1<<z))])
                sol.add_clause([present(1<<z,ij)])
            for u,v in combinations(Z,2):
                sol.add_clause([eq[u,v],-present(0,ij|(1<<u)|(1<<v))])

        for r,q in rowid.items():
            for x in V:
                groups = [[v for v in V if sides[v]==s and not r>>v&1
                           and not edge(x,v)] for s in range(3) if s!=sides[x]]
                for Z in groups:
                    cap2(Z,[-q])
                for U,W in (groups,groups[::-1]):
                    for u,v in combinations(U,2):
                        if any(edge(u,w)==edge(v,w) for w in W):
                            sol.add_clause([-q,eq[u,v]])

    root = []
    for x in [v for v in V if sides[v]==0]:
        for y in [v for v in V if sides[v]==1]:
            for z in [v for v in V if sides[v]==2]:
                I = x,y,z
                g = sum(edge(I[i],I[j])<<k for k,(i,j) in enumerate(E3))
                mask = expand(I,7)
                vp = [present(expand(I,t),mask^expand(I,t)) for t in range(8)]
                if I==(0,1,2):
                    root = vp
                else:
                    # Other supports are already impossible by the exact
                    # pair totals, so only block eliminated initial states.
                    for s in range(256):
                        if (s,g) in states and (s,g) not in live:
                            sol.add_clause([-v if s>>i&1 else v for i,v in enumerate(vp)])
    aa = [present(t,(7^t)|120) for t in range(8)] if kind=="anchor" else None
    return sol,root,aa

def prune(kind,live,all_targets):
    out = set()
    for f in range(8):
        needs = {s:(s if kind=="anchor" else 1) for s,g in live if g==f}
        for h in representative_flags(kind):
            if not any(needs.values()):
                break
            ctx = instance(kind,f,h,live,all_targets)
            if ctx is None:
                continue
            sol,root,aa = ctx
            with sol:
                for s in needs:
                    if monotonic()>deadline:
                        raise TimeoutError
                    if not needs[s]:
                        continue
                    ass = [v if s>>j&1 else -v for j,v in enumerate(root)]
                    if aa is None:
                        if sol.solve(assumptions=ass):
                            needs[s] = 0
                    else:
                        for a in range(8):
                            if needs[s]>>a&1 and sol.solve(assumptions=ass+[aa[a]]):
                                model = set(sol.get_model())
                                needs[s] &= ~sum(1<<t for t,q in enumerate(aa) if q in model)
        out.update((s,f) for s,k in needs.items() if k==0)
    dead = {orbits[sf] for sf in live-out}
    return {sf for sf in out if orbits[sf] not in dead}

try:
    baseline = states.copy()
    for all_targets in (False,True):
        live = baseline.copy()
        for step in range(1,21):
            old = live.copy()
            counts = []
            for kind in ("single","double","anchor"):
                live = prune(kind,live,all_targets)
                counts.append(len(live))
                if not live:
                    break
            print("cap on", "all four targets" if all_targets else "A only",
                  "round",step,"single/double/anchor survivors",counts,
                  "seconds",round(monotonic()-start,1),flush=True)
            if live==old or not live:
                print("terminal unordered states:",len({orbits[sf] for sf in live}),
                      "histogram (G edges, number of A vertices missing triple):",
                      sorted(Counter((f.bit_count(),0 if not s&1 else (1 if s&2 else 2))
                                     for s,f in live).items()),flush=True)
                break
        baseline = live
        if not live:
            break
except TimeoutError:
    print("time limit; no terminal conclusion for unfinished case")
```
