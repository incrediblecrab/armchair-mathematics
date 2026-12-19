```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Independent two-round verifier: no SAT solver, CNF, proof log, or prior
# status lists. Branch only on which neighbor traces a single graph realizes.
def bits(m):
    while m:
        h = m & -m
        yield h.bit_length() - 1
        m ^= h

def seed(e, t):
    edges = [(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),
             (3,4),(3,5),(3,6),(3,7)]
    edges += [p for h,p in enumerate(((5,6),(5,7),(6,7))) if e >> h & 1]
    if t is not None:
        edges += [(0,8),(3,8)] + [(v,8) for h,v in enumerate((4,6,7)) if t >> h & 1]
    A = [0] * (8 + (t is not None))
    for a,b in edges:
        A[a] |= 1 << b
        A[b] |= 1 << a
    return A

def code(A,S):
    return sum(((A[i] >> j) & 1) << h for h,(i,j) in enumerate(cb(S,2)))

pats, one, two = set(), {}, {}
for p in permutations(range(6)):
    if p[0] > p[-1]:
        continue
    A = [0]*6
    for i,j in zip(p,p[1:]):
        A[i] |= 1 << j
        A[j] |= 1 << i
    pats.add(code(A,range(6)))
    one.setdefault(code(A,range(5)),set()).add(A[5] & 31)
    two.setdefault((code(A,range(4)),A[4]&15,(A[4]>>5)&1),set()).add(A[5]&15)
assert len(pats) == 360

@lru_cache(None)
def projections(n,S):
    groups = [0]*(1 << len(S))
    index = []
    for t in range(1 << n):
        k = sum(((t>>v)&1)<<i for i,v in enumerate(S))
        groups[k] |= 1 << t
        index.append(k)
    return groups,index

def role(t):
    return 'O' if not t&8 else 'Y' if t&1 else 'J' if t&2 else 'B' if t&4 else 'U'

def minimal(ms):
    out = []
    for m in sorted(set(ms), key=lambda x:(x.bit_count(),x)):
        if not any((a&m)==a for a in out):
            out.append(m)
    return tuple(out)

class Verifier:
    def __init__(self,A):
        n = len(A)
        live = (1 << (1<<n)) - 2
        for S in cb(range(n),5):
            g,_ = projections(n,S)
            for k in one.get(code(A,S),()):
                live &= ~g[k]
        T = [t for t in bits(live) if role(t)!='U' or t&48==48]
        self.full = (1<<len(T))-1
        bad = [[0]*(1<<n) for _ in range(2)]
        for S in cb(range(n),4):
            g,idx = projections(n,S)
            c = code(A,S)
            for h in range(2):
                block = [sum(g[v] for v in two.get((c,k,h),())) for k in range(16)]
                for t in T:
                    bad[h][t] |= block[idx[t]]
        C = [a|(1<<i) for i,a in enumerate(A)]
        by = [sum(1<<j for j,t in enumerate(T) if t>>i&1) for i in range(n)]
        self.named_caps = [(by[i],11-A[i].bit_count()) for i in range(n)]
        self.forced, self.incompat = [], []
        terminal = set()
        adj = [a | (b<<n) for a,b in zip(C,by)]
        for i,t in enumerate(T):
            f = excl = 0
            move = t | (1<<(n+i))
            if role(t)=='O' or not bad[1][t]&1:
                terminal.add(n+i)
            for j,u in enumerate(T):
                if i==j:
                    continue
                edge = not ((bad[1][t]>>u)&1)
                nonedge = not ((bad[0][t]>>u)&1) and {role(t),role(u)}!={'B','U'}
                if edge:
                    move |= 1<<(n+j)
                    if not nonedge:
                        f |= 1<<j
                elif not nonedge:
                    excl |= 1<<j
            self.forced.append((f,11-t.bit_count()))
            self.incompat.append(excl)
            adj.append(move)
        Ds = list(cwr(range(n),3))
        moves = {D:sorted({tuple(sorted(x)) for x in product(*(bits(C[d]) for d in D))}) for D in Ds}
        safe = {D:~(adj[D[0]]|adj[D[1]]|adj[D[2]]) for D in Ds}
        named = (1<<n)-1
        @lru_cache(None)
        def last(D,z):
            # Conjunction of hitting requirements for one remaining round.
            # Empty conjunction = true; requirement with empty mask = false.
            ms = [] if z<n else [1<<(z-n)]
            if z not in terminal:
                for F in moves[D]:
                    replies = adj[z] & safe[F]
                    if not replies:
                        return (0,)
                    if not (replies & named):
                        ms.append(replies>>n)
            return minimal(ms)
        roots = [((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]
        if n==9:
            roots.append(((1,2,5),8))
        atoms, choices = [], set()
        for D,z in roots:
            for F in moves[D]:
                # Disjunction over possible FIRST replies; each alternative
                # is a conjunction of hitting requirements for the NEXT move.
                alts = {last(F,q) for q in bits(adj[z]&safe[F])} - {(0,)}
                if () in alts:
                    continue
                simple = 0
                for a in alts:
                    if len(a)==1:
                        simple |= a[0]
                alts = {a for a in alts if len(a)>1}
                if simple:
                    alts.add((simple,))
                if not alts:
                    atoms.append(0)
                elif len(alts)==1:
                    atoms.extend(next(iter(alts)))
                else:
                    choices.add(tuple(sorted(alts)))
        self.atoms = minimal(atoms)
        self.choices = sorted(choices,key=lambda a:(len(a),a))
        self.stats = Counter()

    def solve(self,selected,excluded,end):
        self.stats['nodes'] += 1
        if monotonic() >= end:
            return '?'
        poss = self.full & ~excluded
        for mask,k in self.named_caps:
            d = (selected&mask).bit_count()
            if d>k:
                return 'U'
            if d==k:
                poss &= ~(mask & ~selected)
        for i in bits(selected):
            poss &= ~self.incompat[i]
        for i,(mask,k) in enumerate(self.forced):
            d = (selected&mask).bit_count()
            if d>k:
                poss &= ~(1<<i)
            elif d==k and selected>>i&1:
                poss &= ~(mask & ~selected)
        if selected & ~poss:
            return 'U'
        best = None
        for mask in self.atoms:
            if mask&selected:
                continue
            b = mask&poss
            if not b:
                return 'U'
            if best is None or b.bit_count()<best.bit_count():
                best=b
        for alts in self.choices:
            # From each viable alternative choose one still-unhit clause.
            # At least one type in their UNION must be selected. If an
            # alternative is already satisfied, this requirement is met.
            union = 0
            for alt in alts:
                pending = [m&poss for m in alt if not m&selected]
                if not pending:
                    break
                if 0 not in pending:
                    union |= min(pending,key=lambda m:((m&~union).bit_count(),m))
            else:
                if not union:
                    return 'U'
                if best is None or union.bit_count()<best.bit_count():
                    best=union
        if best is None:
            return 'R'
        assert best and not (best&selected)
        # Disjoint exhaustive children, ordered by the first chosen type.
        ban = self.full & ~poss
        for i in bits(best):
            h = 1<<i
            val = self.solve(selected|h,ban,end)
            if val!='U':
                return val
            ban |= h
        return 'U'

st = monotonic()
cases = [(e,t) for e in range(8) for t in (range(8) if e&2 else [None])
         if not any(code(seed(e,t),S) in pats for S in cb(range(len(seed(e,t))),6))]
assert len(cases)==14
print("Direct finite covering-tree check (U=exhausted, R=relaxation feasible, ?=timeout):",flush=True)
rows = []
for ix,(e,t) in enumerate(cases):
    P = Verifier(seed(e,t))
    end = min(st+275,monotonic()+max(2,(st+273-monotonic())/(len(cases)-ix)))
    val = P.solve(0,0,end)
    row = (e,t,val,P.stats['nodes'],len(P.atoms),len(P.choices))
    rows.append(row)
    print("seed,status,nodes,atomic requirements,disjunctive requirements:",row,flush=True)
print("totals",Counter(r[2] for r in rows),"nodes",sum(r[3] for r in rows),
      "elapsed",round(monotonic()-st,2))
```
