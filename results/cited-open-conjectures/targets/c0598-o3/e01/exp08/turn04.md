```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

H = (1, 2, 4, 8)
T = tuple(s for s in range(1, 16) if s.bit_count() <= 2)
def key(s, t, a, b):
    return (*sorted((s.bit_count(), t.bit_count())), (s&t).bit_count(), int(a), int(b))
keys = sorted({key(s,t,a,b) for s,t,a,b in product(T,T,range(2),range(2))
               if not (s == t and a and b)})
var = {k:i+1 for i,k in enumerate(keys)}
assert len(var) == 26
YES = 27  # Constant in adjacency tables, not a SAT variable.
def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
def partitions(n, cap):
    p = [()]
    for _ in range(n):
        p = [x+(a,) for x in p for a in range(min(cap, max(x, default=-1)+2))]
    return p

def check(A, B):
    V = [(h,-1,-1) for h in H] + list(product(T, range(A), range(B)))
    ID = {x:i for i,x in enumerate(V)}
    n = len(V)
    r = ID[8,0,0]
    def relation(x,y):
        if x == y: return YES  # Closed neighborhoods throughout the trap test.
        s,a,b = x; t,c,d = y
        if a < 0 or c < 0:
            return YES if (a == c == -1 or s&t) else 0
        return var[key(s,t,a==c,b==d)]
    L = [[relation(x,y) for y in V] for x in V]

    # A bad mask must allow an escape from EVERY tested first cop move.
    # An escape q gives a conjunction of at most two signed mask bits:
    # q belongs to N[r], but not to N[e] or either occupied hub's neighborhood.
    trap = {}
    moves = [(sum(h),None) for h in combinations(H,3)]
    moves += [(sum(h),i) for h in combinations(H,2) for i,(s,a,b) in enumerate(V)
              if 0 <= a <= 1 and 0 <= b <= 1 and s&7]
    for h,e in moves:
        terms = set()
        for q,(t,c,d) in enumerate(V):
            if c < 0 or t&h: continue
            u = L[r][q]; v = L[e][q] if e is not None else 0
            if u == 0 or v == YES or u == v: continue
            terms.add(tuple(sorted(([u] if u != YES else []) + ([-v] if v else []))))
        if () in terms: continue
        singles = {z[0] for z in terms if len(z)==1}
        form = tuple(sorted(z for z in terms if len(z)<2 or singles.isdisjoint(z)))
        trap.setdefault(form,(h,e))

    def cube(p):
        y = z = 0
        for j in range(1,6):
            for i in range(j):
                v = L[p[i]][p[j]]
                edge = (j == i+1)
                if v in (0, YES):
                    if edge != (v == YES): return None
                elif edge: y |= 1<<(v-1)
                else: z |= 1<<(v-1)
        return None if y&z else (y,z)

    # Cheap short-clause witnesses, each checked against all 15 pairs.
    p2 = {}
    for j in range(3):
        slots = [i for i in range(6) if i not in (j,j+1)]
        choices = [[s for s in T if bool(s&1)==(abs(i-j)==1)
                    and bool(s&2)==(abs(i-j-1)==1)] for i in slots]
        for tags in product(*choices):
            for aa,bb in product(partitions(4,A), partitions(4,B)):
                ext = [ID[x] for x in zip(tags,aa,bb)]
                if len(set(ext))<4: continue
                p = tuple(ext[:j]+[0,1]+ext[j:])
                c = cube(p)
                if c is not None: p2.setdefault(c,p)
    candidates = sorted(p2, key=lambda c:((c[0]|c[1]).bit_count(),c))

    def concrete(m):
        cl = [sum(1<<j for j,v in enumerate(row)
                  if v == YES or (v and (m>>(v-1))&1)) for row in L]
        N = [x^(1<<i) for i,x in enumerate(cl)]
        allv = (1<<n)-1
        def extend(p, avail, opts):
            if not opts: return None
            if len(p)==5: return p+(next(indices(opts)),)
            for i in indices(opts):
                q = extend(p+(i,),avail&~cl[i],avail&N[i])
                if q is not None: return q
        for i in (0, ID[1,0,0], ID[3,0,0]):
            p = extend((i,),allv&~cl[i],N[i])
            if p is not None:
                return "P6",cube(p),p
        for a,b,c in combinations(range(n),3):
            if cl[a]|cl[b]|cl[c] != allv: continue
            req = []
            for j in range(n):
                vals = (L[a][j],L[b][j],L[c][j])
                if YES not in vals:
                    req.append(sum(1<<(v-1) for v in set(vals) if v)&m)
            assert all(req)
            y=m
            for i in indices(m):
                trial = y^(1<<i)
                if all(t&trial for t in req): y=trial
            return "dom",(y,0),(a,b,c)
        raise AssertionError(("P6-free gamma-four mask lacks two-turn trap", A,B,m))

    with Solver(name="g4") as so:
        nv = 26
        aux = {}; item = {}; guards = []
        def guard(cl, kind, witness):
            nonlocal nv
            nv += 1
            guards.append(nv); item[nv] = (kind,witness)
            so.add_clause([-nv]+cl)
        for f,move in trap.items():
            terms = []
            for t in f:
                if len(t)==1: terms.append(t[0]); continue
                if t not in aux:
                    nv += 1; aux[t]=nv
                    for lit in t: so.add_clause([-nv,lit])
                    so.add_clause([nv]+[-lit for lit in t])
                terms.append(aux[t])
            guard(terms,"trap",move)
        active = {v for row in L for v in row if 1<=v<=26}
        for v in range(1,27):
            if v not in active: so.add_clause([-v])
        while so.solve(assumptions=guards):
            m = sum(1<<(v-1) for v in so.get_model() if 1<=v<=26)
            c = next((c for c in candidates if c[0]&m==c[0] and not(c[1]&m)),None)
            if c is None: kind,c,p = concrete(m)
            else: kind,p = "P6",p2[c]
            assert c is not None and c[0]&m==c[0] and not(c[1]&m)
            guard([-i-1 for i in indices(c[0])]+[i+1 for i in indices(c[1])],kind,p)
        # Recheck UNSAT with only the printed core size, and drop redundancies.
        core = list(so.get_core())
        for g in core[:]:
            test = [v for v in core if v!=g]
            if not so.solve(assumptions=test): core=test
        assert not so.solve(assumptions=core)
        cnt = Counter(item[g][0] for g in core)
        print((A,B),"independent trap-obstruction CNF: UNSAT; core",dict(cnt),flush=True)
        if (A,B)==(4,4):
            print("4x4 core trap moves (occupied hub mask, exterior or None):",
                  [(h,None if e is None else V[e]) for g in core if item[g][0]=="trap"
                   for h,e in [item[g][1]]])
            print("4x4 core P6 templates:",[[V[i] for i in item[g][1]] for g in core
                                           if item[g][0]=="P6"],flush=True)

start = monotonic()
for A,B in combinations_with_replacement(range(1,5),2):
    check(A,B)
print("Seconds:",round(monotonic()-start,2))
```
