```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independent compatibility check for cover number two. No per-column
# charge filter: one SAT variable per possible Y-edge, and all repairs
# must use the SAME assignment to those variables.
def bits(z):
    while z:
        a = z & -z
        yield a.bit_length()-1
        z ^= a

def solve_profile(J, masks, lo, bmax):
    c,y = len(J),len(masks)
    s,S,T = c-2,(1<<c)-1,(1<<y)-1
    pairs = list(combinations(range(y),2))
    pool = IDPool()
    edge = {p:pool.id(("edge",p)) for p in pairs}
    star = [[0]*y for _ in range(y)]
    for p,(i,j) in enumerate(pairs):
        star[i][j] = star[j][i] = 1<<p
    E = [2**i+2**j for i,j in combinations(range(c),2) if J[i]>>j&1]

    @lru_cache(None)
    def alpha(U):
        common, nonempty = S, False
        for e in E:
            if U&e == e:
                common &= e
                nonempty = True
        return U.bit_count() - (0 if not nonempty else 1 if common else 2)

    # For each possible Y portion W of a repair clique, precompute
    # its common columns and the Y-edges it requires internally.
    cols, inside = [S]*(T+1), [0]*(T+1)
    for W in range(1,T+1):
        a = W & -W
        i = a.bit_length()-1
        V = W^a
        cols[W] = cols[V] & ~masks[i]
        inside[W] = inside[V] | sum(star[i][j] for j in bits(V))
    cw = [S & ~(J[i]|1<<i) for i in range(c)] + [S & ~M for M in masks]
    yw = [sum(1<<j for j,M in enumerate(masks) if not M>>i&1)
          for i in range(c)] + [T^(1<<j) for j in range(y)]

    with Solver(name="g3") as sol:
        if bmax < len(edge):
            sol.append_formula(CardEnc.atmost(list(edge.values()),bmax,vpool=pool).clauses)
        for i,l in enumerate(lo):
            if l:
                sol.append_formula(CardEnc.atleast([v for p,v in edge.items() if i in p],
                                                   l,vpool=pool).clauses)
        if not sol.solve():
            return "degree/budget"
        aux = {}
        def impose(u,v):
            U,A = cw[u]&cw[v],yw[u]&yw[v]
            # x can augment a column-only witness exactly for J-edges.
            if alpha(U) + int(v<c) >= s:
                return
            clause = [edge[u-c,v-c]] if u>=c else []
            W = A
            while W:
                r = W.bit_count()
                if r<=s and r+alpha(U&cols[W])>=s:
                    need = inside[W]
                    for i in (u,v):
                        if i>=c:
                            need |= sum(star[i-c][j] for j in bits(W))
                    if not need:
                        return
                    if need.bit_count()<=bmax:
                        if need not in aux:
                            es = [edge[pairs[j]] for j in bits(need)]
                            if len(es)==1:
                                aux[need] = es[0]
                            else:
                                a = aux[need] = pool.id()
                                for e in es:
                                    sol.add_clause([-a,e])
                        clause.append(aux[need])
                W = (W-1)&A
            sol.add_clause(clause)
        phases = [
            ("J-edge", ((i,j) for i,j in combinations(range(c),2) if J[i]>>j&1)),
            ("column-row", ((i,c+j) for j,M in enumerate(masks) for i in bits(M))),
            ("row-row", ((c+i,c+j) for i,j in pairs))
        ]
        for label, nonedges in phases:
            for u,v in nonedges:
                impose(u,v)
            if not sol.solve():
                return label
        model = set(sol.get_model())
        return ("SURVIVOR",tuple(p for p,v in edge.items() if v in model))

def audit():
    counts = Counter()
    for a,b,t,e in product(range(7),range(7),range(7),range(2)):
        c = 2+a+b+t
        if a<b or c<5:
            continue
        E = [(0,i) for i in range(2,2+a)] + [(1,i) for i in range(2+a,2+a+b)]
        E += [(j,i) for j in (0,1) for i in range(2+a+b,c)] + [(0,1)]*e
        J = [0]*c
        for i,j in E:
            J[i] |= 1<<j
            J[j] |= 1<<i
        R = max(map(int.bit_count,J))
        if not all(J) or R>6 or R==len(E):
            continue
        covers = [2**i+2**j for i,j in combinations(range(c),2)
                  if all(i in p or j in p for p in E)]
        assert R==J[0].bit_count() and R>=2 and all(z&1 for z in covers)
        masks = sorted({0,*covers,*(1<<i for z in covers for i in bits(z))})
        low = [max([M.bit_count(),*[(M|J[i]).bit_count()-2 for i in bits(M)]])
               for M in masks]
        cost = [l+2-2*M.bit_count() for l,M in zip(low,masks)]
        K = 2*len(E)-4
        P = K//(R-1)-(R-2)
        key = ("s=3" if c==5 else "s>=4",R)
        counts[key,"shapes"] += 1
        def visit(j,p,k,ns):
            if j<len(masks):
                masked = masks[j]&1
                cap = p if masked else k
                if cost[j]:
                    cap = min(cap,k//cost[j])
                for z in range(cap+1):
                    yield from visit(j+1,p-z*masked,k-z*cost[j],ns+[z])
            else:
                yield ns
        if P<0:
            continue
        for ns in visit(0,P,K,[]):
            y = sum(ns)
            if any(sum(z for M,z in zip(masks,ns) if not M>>i&1)<J[i].bit_count()
                   for i in range(c)):
                continue
            if any(z and l>=y for l,z in zip(low,ns)):
                continue
            ms = [M for M,z in zip(masks,ns) for _ in range(z)]
            ls = [l for l,z in zip(low,ns) for _ in range(z)]
            bmax = len(E)-2+sum(M.bit_count() for M in ms)-y
            assert 2*bmax>=sum(ls)
            counts[key,"profiles"] += 1
            result = solve_profile(J,ms,ls,bmax)
            if isinstance(result,tuple):
                print("survivor:",(a,b,t,e),ms,result)
                result = "SURVIVOR"
            counts[key,result] += 1
    print("range, R | shapes, profiles | first UNSAT phase: degree/budget, J-edge, column-row, row-row | SAT")
    for key in sorted({k for k,_ in counts}):
        print(*key,*(counts[key,field] for field in
                     ("shapes","profiles","degree/budget","J-edge","column-row","row-row","SURVIVOR")))
audit()
```
