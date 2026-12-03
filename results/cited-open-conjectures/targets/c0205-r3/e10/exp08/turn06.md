```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

V = range(14)
A, B = set(range(7)), set(range(7,14))
K, L, S = {7,11,12}, {1,5,6}, {4,13}
H0 = {(7,0),(8,0),(8,1),(9,2),(10,3),(11,4),(12,4),(13,5),(13,6)}

def run(extra, budget):
    H = H0 | {extra}
    E = [(u,v) for u in V for v in V if u != v
         and not (u in B and v in A and (u,v) not in H)
         and not (u in K and v not in K|S and (u,v)!=(7,0))
         and not (v in L and u not in L|S and (u,v)!=(8,1))]
    I = range(len(E))
    heavy = [i for i in I if E[i] in H]
    pool = IDPool()
    d,c,t = [[pool.id((z,i)) for i in I] for z in 'dct']
    end = monotonic()+budget
    stats = Counter()
    packs = set()

    with Solver(name='g4') as sat:
        def card(ids,k,eq=True):
            f = CardEnc.equals if eq else CardEnc.atmost
            sat.append_formula(f(lits=ids,bound=k,vpool=pool,
                                 encoding=EncType.seqcounter).clauses)
        for i in heavy: sat.add_clause([d[i]])
        card(c,1); card(t,3)
        for i in I:
            sat.add_clause([-c[i],d[i]])
            sat.add_clause([-t[i],d[i]])
        for x in V:
            out = [i for i,(u,v) in enumerate(E) if u==x]
            inc = [i for i,(u,v) in enumerate(E) if v==x]
            card([d[i] for i in out],3+(x in B))
            card([d[i] for i in inc],3+(x in A))
            for ix in (out,inc):
                card([j for i in ix for j in (c[i],t[i])],1,False)
            cross = ([d[i] for i in out if E[i][1] in B] if x in A
                     else [d[i] for i in inc if E[i][0] in A])
            card(cross,1,False)

        def base_cut(D):
            row = [0]*14
            for i in D:
                u,v = E[i]
                row[u] |= 1<<v
            for a,b in combinations(V,2):
                live = 16383 ^ (1<<a) ^ (1<<b)
                z = live
                while z:
                    seen = front = z & -z
                    z -= front
                    while front:
                        bit = front & -front
                        front -= bit
                        new = row[bit.bit_length()-1] & live & ~seen
                        front |= new
                        seen |= new
                    if seen != live:
                        return [d[i] for i,(u,v) in enumerate(E)
                                if seen>>u&1 and (live^seen)>>v&1]
            return None

        def packing(D,e):
            u,v = E[e]
            src,dst = 2*u+1,2*v
            adj = [0]*28
            for x in V: adj[2*x] = 1<<(2*x+1)
            for i in D:
                if i!=e:
                    a,b = E[i]
                    adj[2*a+1] |= 1<<(2*b)
            for _ in range(3):
                par = [-1]*28
                front = 1<<src
                unseen = ((1<<28)-1)^front
                while front and par[dst]<0:
                    nxt = 0
                    while front:
                        bit = front & -front
                        front -= bit
                        a = bit.bit_length()-1
                        ns = adj[a]&unseen
                        unseen ^= ns
                        nxt |= ns
                        while ns:
                            h = ns & -ns
                            ns -= h
                            par[h.bit_length()-1] = a
                    front = nxt
                if par[dst]<0: return None
                x = dst
                while x!=src:
                    y = par[x]
                    adj[y] ^= 1<<x
                    adj[x] |= 1<<y
                    x = y
            return tuple(i for i in D if i!=e and
                         not (adj[2*E[i][0]+1]>>(2*E[i][1])&1))

        def add(e,p,strict):
            key = strict,e,p
            if key in packs: return
            packs.add(key)
            hit = (e,*p)
            clause = [-d[i] for i in p if i not in heavy]+[c[i] for i in hit]
            if not strict: clause.append(t[e])
            tr = hit if strict else p
            for j in tr:
                sat.add_clause(clause+[t[i] for i in tr if i!=j])

        # No named bypass arc is imposed. Each strong compatible base is eligible.
        for strict in (False,True):
            while monotonic()<end:
                if not sat.solve():
                    print("extra",extra,"all strong compatible fillings, no named bypass imposed:",
                          "UNSAT", "locally fixed" if strict else "globally fixed",
                          "screen; zero surviving choices;",dict(stats),"packings",len(packs),
                          flush=True)
                    return
                model = set(sat.get_model())
                D = tuple(i for i in I if d[i] in model)
                cy = next(i for i in I if c[i] in model)
                tr = tuple(i for i in I if t[i] in model)
                switches = {cy,*tr}
                assert len(switches)==4 and len(D)==49
                stats['models'] += 1
                found = False
                for stationary in tr:
                    dep = switches-{stationary}
                    present = tuple(i for i in D if i not in dep)
                    for e in heavy:
                        if e in dep or (not strict and e==stationary): continue
                        p = packing(present,e)
                        if p is not None:
                            add(e,p,strict)
                            found = True
                if found: continue
                cut = base_cut(D)
                if cut is not None:
                    sat.add_clause(cut)
                    stats['nonstrong_base_cuts'] += 1
                    continue
                print("extra",extra,"survives","local" if strict else "global",
                      "rows",[sum(1<<E[i][1] for i in D if E[i][0]==x) for x in V],
                      "cycle",E[cy],"transpositions",[E[i] for i in tr],
                      dict(stats),"packings",len(packs),flush=True)
                break
            else:
                print("extra",extra,"time cap, not an exclusion",dict(stats),
                      "packings",len(packs),flush=True)
                return

for extra in [(9,3),(10,2)]:
    run(extra,130)
```
