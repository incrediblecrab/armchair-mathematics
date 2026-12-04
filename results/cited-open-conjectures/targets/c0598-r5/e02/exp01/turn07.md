```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType

# No bound on any clique. Fix A and minimize |A \ (N[x] U N[y])|
# over pairs in different outside cliques. Name the minimizing pair
# x in B, y in C, and call its missed set S. For every other named
# cross-pair, its missed set cannot be a strict subset of S.
#
# On a finite projection this subset test is EXACT for the cardinality
# inequalities, not just necessary: give every represented A row outside
# S multiplicity greater than the total size of S. True-twin copies in
# a clique cannot introduce an induced P6.
def emask(E):
    return sum(1 << (j*(j-1)//2+i) for i,j in E)

bad = [defaultdict(set) for _ in range(3)]
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    E = {tuple(sorted(e)) for e in zip(p,p[1:])}
    for na in range(3):
        q = 6-na
        if na == 2 and (4,5) not in E:
            continue
        h = emask((i,j) for i,j in E if j < q)
        sig = tuple(sorted(sum(1<<i for i in range(q) if (i,j) in E)
                           for j in range(q,6)))
        bad[na][h].add(sig)

n = 8
subs = {k:list(combinations(range(n),k)) for k in (4,5,6)}
@lru_cache(None)
def expand(I,t):
    return sum(((t>>j)&1)<<i for j,i in enumerate(I))

def projections(E,I):
    return emask((a,b) for a,b in combinations(range(len(I)),2)
                 if (I[a],I[b]) in E)

def branch(kind,e,flags):
    # 0=x, 1=y, 2=s and 3=t in D: s,t are both missed by x,y
    # and are the D side of their required matching into A.
    if kind == "two outside pairs":
        # Guards (x,s) demand two C vertices 4,5; (y,s) demand two B
        # vertices 6,7. Copies permit fresh names even if a witness
        # coincided with an earlier vertex in its clique.
        sides = (0,1,2,2,1,1,0,0)
        free = ((3,4),(3,5),(3,6),(3,7),(4,6),(4,7),(5,6),(5,7))
        fixed = set()
        obligations = [(0,1,2,3),(0,2,4,5),(1,2,6,7)]
    else:
        # Pick a in S adjacent to s and not t. Guards (x,a) demand a
        # C4 on C vertices 4,5 and D vertices 6,7. Its A row is fixed.
        sides = (0,1,2,2,1,1,2,2)
        free = ((1,6),(1,7),(2,4),(2,5),(3,4),(3,5))
        fixed = {(4,6),(5,7)}
        obligations = [(0,1,2,3)]
    E = {(i,j) for i,j in combinations(range(n),2) if sides[i]==sides[j]}
    E |= fixed | {ij for h,ij in enumerate(free) if flags>>h&1}
    if e:
        E.add((0,1))
    return E,sides,obligations

def canonical(E,kind):
    # Only use permutations preserving the named witness obligations.
    gens = ([(4,5)],[(6,7)],[(0,1),(4,6),(5,7)]) if kind=="two outside pairs" else ([(4,5),(6,7)],)
    orbit = {tuple(range(n))}
    for swaps in gens:
        f = list(range(n))
        for i,j in swaps:
            f[i],f[j] = f[j],f[i]
        orbit |= {tuple(f[v] for v in p) for p in orbit}
    return min(emask({tuple(sorted((p[i],p[j]))) for i,j in E}) for p in orbit)

def test(E,sides,obligations,kind):
    if any(projections(E,I) in bad[0] for I in subs[6]):
        return "outside P6",None
    rows = list(range(1<<n))
    for I in subs[5]:
        mask = expand(I,31)
        forbid = {expand(I,s[0]) for s in bad[1].get(projections(E,I),())}
        if forbid:
            rows = [r for r in rows if r&mask not in forbid]
    cnf = []
    top = len(rows)
    cache = {}
    def present(ones,zeros):
        nonlocal top
        key = (ones,zeros)
        if key not in cache:
            rr = [j for j,r in enumerate(rows,1)
                  if r&ones==ones and not r&zeros]
            top += 1
            v = cache[key] = top
            cnf.append([-v]+rr)
            cnf.extend([v,-j] for j in rr)
        return cache[key]
    for I in subs[4]:
        mask = expand(I,15)
        for t,u in bad[2].get(projections(E,I),()):
            a,b = expand(I,t),expand(I,u)
            cnf.append([-present(a,mask^a),-present(b,mask^b)])
    for i,j,v,w in obligations:
        for a,b in ((v,w),(w,v)):
            cnf.append([present(1<<a,(1<<i)|(1<<j)|(1<<b))])
    if kind=="anchor guard":
        cnf.append([present(4,255^4)])

    # A row of S hit by i or j forces a compensating row outside S
    # missed by both. Every cross-pair also has to miss some A vertex.
    for i,j in combinations(range(n),2):
        if sides[i]==sides[j] or (i,j)==(0,1):
            continue
        ij = (1<<i)|(1<<j)
        cnf.append([present(0,ij)])
        new = [present(1<<z,ij) for z in (0,1) if z not in (i,j)]
        for z in (i,j):
            if z not in (0,1):
                cnf.append([-present(1<<z,3)]+new)
    with Glucose4(bootstrap_with=cnf) as sol:
        if not sol.solve():
            return "no extremal projection",None
        mod = set(sol.get_model())
        example = [r for j,r in enumerate(rows,1) if j in mod]
        # Test the smallest possible positive minimum: exactly two.
        # The two orientations at s,t force two different S rows.
        # All rows outside S may still be replicated without bound.
        small = [j for j,r in enumerate(rows,1) if not r&3]
        enc = CardEnc.atmost(small,bound=2,top_id=top,encoding=EncType.seqcounter)
        for c in enc.clauses:
            sol.add_clause(c)
        if not sol.solve():
            return "minimum >2 only",example
        mod = set(sol.get_model())
        return "minimum 2 feasible",[r for j,r in enumerate(rows,1) if j in mod]

for kind,nfree in (("two outside pairs",8),("anchor guard",6)):
    for e in (0,1):
        reps = {}
        weights = Counter()
        for flags in range(1<<nfree):
            E,sides,obs = branch(kind,e,flags)
            k = canonical(E,kind)
            reps.setdefault(k,(flags,E,sides,obs))
            weights[k] += 1
        counts, labeled, examples = Counter(),Counter(),{}
        for k,(flags,E,sides,obs) in reps.items():
            status,rows = test(E,sides,obs,kind)
            counts[status] += 1
            labeled[status] += weights[k]
            if rows is not None:
                examples.setdefault(status,(flags,rows))
        print(kind,"xy edge",e,"classes",dict(counts),"labeled",dict(labeled),
              "sample projections (free-edge flags, A row masks)",examples,flush=True)
```
