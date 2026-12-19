```python
from itertools import combinations, product
from functools import cache
from collections import Counter
from time import monotonic
from random import Random
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
A, B, Z = range(5), range(5, 10), 10
V = (1 << 21) - 1
deletions = [sum(1 << x for x in s) for k in range(3)
             for s in combinations(range(21), k)]
assert len(deletions) == 232

@cache
def trees(n):
    if n == 1: return ((),)
    out = []
    def build(rem, lo, cs):
        if not rem:
            out.append(tuple(cs))
        elif len(cs) < 3:
            for k in range(lo, rem+1):
                for t in trees(k):
                    if cs and k == lo and t < cs[-1]: continue
                    build(rem-k, k, cs+[t])
    build(n-1, 1, [])
    return tuple(out)

def edges(t, u):
    nxt = [5, 0]
    E = []
    def walk(v, side, cs):
        for sub in cs:
            w = nxt[1-side]
            nxt[1-side] += 1
            E.append((v,w) if side == 0 else (w,v))
            walk(w, 1-side, sub)
    walk(Z, 0, t)
    walk(Z, 1, u)
    return tuple(E) if nxt == [10,5] else None

options = [list(combinations([v for v in range(6) if v != x], 2+(x>=2))) for x in A]
margins = set()
for rows in product(*options):
    d = [4]*5+[3]
    for row in rows:
        for y in row: d[y] -= 1
    if min(d) >= 0: margins.add((tuple(sorted(d[:5])),d[5]))
shapes = []
for i in (5,6,7):
    for t in trees(1+i):
        for u in trees(11-i):
            if i == 5 and u < t: continue
            E = edges(t,u)
            if E is None: continue
            r,c = (Counter(e[k] for e in E) for k in (0,1))
            if (tuple(sorted(r[v] for v in B)),r[Z]) not in margins: continue
            if (tuple(sorted(c[v] for v in A)),c[Z]) not in margins: continue
            shapes.append((i,E))
assert Counter(i for i,E in shapes) == {5:66,6:119,7:126}

def orbit(e, sign=0):
    x,y = e
    return tuple((20 if x==Z else 2*x+s, 20 if y==Z else 2*y+(s^sign)) for s in (0,1))

def flip(x): return x^1 if x<20 else 20

def reach(rows, x, allowed):
    todo = seen = 1<<x
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

def build(E, mode):
    p, C = IDPool(), []
    fixed = p.id()
    C.append([fixed])
    cells = {}
    phys = {}
    def hi(lits, h):
        if h >= len(lits): return
        if h < 0: C.append([]); return
        if h == 0: C.extend([-v] for v in lits); return
        if h == 1 and len(lits)<=12:
            C.extend([-v,-w] for v,w in combinations(lits,2)); return
        C.extend(CardEnc.atmost(lits, bound=h, vpool=p, encoding=EncType.seqcounter).clauses)
    def lo(lits, h):
        if h<=0: return
        if h==1: C.append(list(lits)); return
        hi([-v for v in lits],len(lits)-h)
    def eq(lits, h):
        hi(lits,h); lo(lits,h)
    for e in E:
        cells[e] = fixed
        for a in orbit(e): phys[a] = fixed
    possible = ([(x,y) for x in A for y in range(11) if x!=y]
                + [(x,y) for x in (*B,Z) for y in B if x!=y])
    for e in possible:
        assert e not in cells
        v = cells[e] = p.id()
        if Z in e:
            for a in orbit(e): phys[a] = v
        else:
            f,g = p.id(),p.id()
            C.extend(([-f,v],[-g,v],[-v,f,g],[-f,-g]))
            for s,l in enumerate((f,g)):
                for a in orbit(e,s): phys[a] = l
    for v in range(11):
        for k,deg in [(0,3+(v in B)),(1,3+(v in A))]:
            L = [h for e,h in cells.items() if e[k]==v]
            eq([h for h in L if h!=fixed],deg-L.count(fixed))
    for x in A: hi([cells[x,y] for y in B],1)
    for y in B: hi([cells[x,y] for x in A],1)
    eq([cells[x,y] for x in A for y in B],2)

    if mode != 'control':
        heavy = [a for e in E for a in orbit(e)]
        adj = {}
        for x,y in heavy:
            a,b = (0,x),(1,y)
            adj.setdefault(a,[]).append(b)
            adj.setdefault(b,[]).append(a)
        def mass(a,par):
            return 1+2*(a[1]==20)+sum(mass(b,a) for b in adj[a] if b!=par)
        cuts = {}
        for e in E:
            a,af = orbit(e)
            x,y = a
            U,W,S = ([p.id() for v in range(21)] for _ in range(3))
            C.extend(([U[x]],[W[y]]))
            for u,w,s in zip(U,W,S): C.extend(([u,w,s],[-u,-w],[-u,-s],[-w,-s]))
            eq(S,2)
            if mode=='full':
                lo(U,1+mass((0,x),(1,y)))
                lo(W,1+mass((1,y),(0,x)))
            cuts[a] = (U,W)
            cuts[af] = tuple([l[flip(v)] for v in range(21)] for l in (U,W))
            for (v,w),h in phys.items():
                if (v,w)!=a:
                    C.append([-U[v],-W[w]] if h==fixed else [-h,-U[v],-W[w]])
        if mode=='full':
            for e,f in combinations(heavy,2):
                for k in (0,1):
                    if e[k]==f[k]:
                        C.extend([-a,-b] for a,b in zip(cuts[e][1-k],cuts[f][1-k]))
    return Solver(name='cadical195',bootstrap_with=C), phys

def test(E, mode, budget):
    sol,phys = build(E,mode)
    lazy = 0
    with sol:
        while True:
            left = budget-sol.accum_stats()['conflicts']
            if left<=0: return None,lazy,None
            sol.conf_budget(left)
            r = sol.solve_limited()
            if r is not True: return r,lazy,None
            model = set(sol.get_model())
            out,inc = [0]*21,[0]*21
            for (x,y),h in phys.items():
                if h in model:
                    out[x] |= 1<<y; inc[y] |= 1<<x
            assert Counter((u.bit_count(),v.bit_count()) for u,v in zip(out,inc)) == {
                (3,4):10,(4,3):10,(6,6):1}
            added = set()
            for S in deletions:
                allow = V^S
                root = (allow&-allow).bit_length()-1
                for d,rows in enumerate((out,inc)):
                    U = reach(rows,root,allow)
                    if U == allow: continue
                    W = allow^U
                    if d: U,W = W,U
                    cl = frozenset(h for (x,y),h in phys.items() if (U>>x)&(W>>y)&1)
                    assert not (cl & model)
                    if cl not in added: sol.add_clause(list(cl)); added.add(cl)
            if added: lazy+=len(added); continue
            wit = {}
            for x in range(21):
                for y in range(21):
                    if not (out[x]>>y)&1: continue
                    out[x] ^= 1<<y
                    for S in deletions:
                        if S & ((1<<x)|(1<<y)): continue
                        U = reach(out,x,V^S)
                        if not ((U>>y)&1):
                            wit[x,y] = (U,S); break
                    out[x] ^= 1<<y
            return True,lazy,(out,wit)

order = list(range(len(shapes))); Random(31021).shuffle(order)
for j in order[:12]:
    r,n,data = test(shapes[j][1],'control',3000)
    if r is True:
        rows,wit = data
        print("positive control shape",j,"passed all 232 deletions;",
              len(wit),"of",sum(v.bit_count() for v in rows),"arcs critical; rows",rows,flush=True)
        break

for mode,budget in [('full',5000),('bare',1000)]:
    counts,unknown,lazy = Counter(),[],0
    for j in order:
        if monotonic()-start > 250: break
        i,E = shapes[j]
        r,n,data = test(E,mode,budget)
        counts[i,str(r)] += 1; lazy+=n
        if r is None: unknown.append(j)
        if r is True:
            rows,wit = data
            assert len(wit)==sum(v.bit_count() for v in rows)
            print("COUNTEREXAMPLE rows",rows,"witnesses (arc:(U,S) masks)",wit,flush=True)
            raise SystemExit
    print(mode,sorted(counts.items()),"connectivity cuts",lazy,
          "unknown ids",unknown,"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start > 250: break
```
