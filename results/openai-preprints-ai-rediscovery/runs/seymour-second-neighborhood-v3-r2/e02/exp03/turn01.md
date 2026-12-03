```python
from itertools import combinations
from collections import Counter
from time import monotonic
from random import Random
from pysat.solvers import Minisat22
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Check the obstruction with the exterior removed. All six child rows
# see exactly the same exterior union because they all contain all of B.
T, a, B = set(range(5)), 5, set(range(6, 11))
core = [{(i+1)%5, (i+2)%5} | B for i in range(5)]
core += [T | B]
core += [{6+(i+1)%5, 6+(i+2)%5} for i in range(5)]
def gap(N, i):
    return len(N[i]) - len(set().union(*(N[j] for j in N[i])) - N[i] - {i})
g = [gap(core, i) for i in range(6)]
assert g == [5]*5 + [10]
print("core gaps:", g, "admissible exterior counts:",
      sorted({g[0]-1,g[0]-2} & {g[5]-1,g[5]-2}), flush=True)

# Search for a surviving gap-one ball. Use labeled exterior slots here:
# their nonempty incidence masks, with multiplicity, give the exact m_I.
# A B->root arc can instead target a fresh exterior slot shared by exactly
# the B vertices that targeted the root. This preserves all tested rows.
def search(A, q, slots, seconds):
    end = monotonic() + seconds
    k = 6+q
    n = k+slots
    bs = range(6,k)
    ext = range(k,n)
    pool = IDPool(start_from=2)
    sat = Minisat22(bootstrap_with=[[1]])
    TRUE, FALSE = 1,-1
    cache = {}
    cuts = set()
    rounds = 0

    def clause(xs):
        xs = set(xs)
        if TRUE not in xs and not any(-x in xs for x in xs):
            sat.add_clause(list(xs-{FALSE}))

    def OR(xs):
        xs = frozenset(xs)-{FALSE}
        if TRUE in xs or any(-x in xs for x in xs): return TRUE
        if not xs: return FALSE
        if len(xs)==1: return next(iter(xs))
        if xs not in cache:
            z = pool.id()
            for x in xs: clause([-x,z])
            clause([-z,*xs])
            cache[xs]=z
        return cache[xs]

    def AND(xs): return -OR(-x for x in xs)

    def atleast(xs,b,cond=1):
        xs = list(xs)
        b -= xs.count(TRUE)
        xs = [x for x in xs if abs(x)!=1]
        if b<=0 or cond==FALSE: return
        if b>len(xs):
            clause([-cond])
        else:
            for c in CardEnc.atleast(xs,b,vpool=pool,encoding=EncType.seqcounter).clauses:
                clause(c+[-cond])

    def lex_desc(L,R):
        eq = TRUE
        for x,y in zip(L,R):
            clause([-eq,x,-y])
            eq = AND([eq,OR([-x,y]),OR([x,-y])])

    D = [[FALSE]*n for _ in range(k)]
    for i in range(6):
        for j in A[i]: D[i][j]=TRUE
    for i in range(k):
        for j in range(i+1,k):
            if j<6: continue
            D[i][j],D[j][i]=pool.id(),pool.id()
            clause([-D[i][j],-D[j][i]])
    for b in bs:
        for x in ext: D[b][x]=pool.id()
        clause([D[i][b] for i in range(6)])
    for b in range(6,k-1):
        lex_desc([D[i][b] for i in range(6)], [D[i][b+1] for i in range(6)])
    for x in range(k,n-1):
        lex_desc([D[b][x] for b in bs], [D[b][x+1] for b in bs])
    for row in D: atleast(row,6)

    for i in range(6):
        sec = []
        for z in range(n):
            if z==i: continue
            hit = OR(AND([D[i][j],D[j][z]]) for j in range(k))
            sec.append(AND([hit,-D[i][z]]))
        # deg(i) - second(i) in {1,2}.
        ls = D[i]+[-x for x in sec]
        atleast(ls,len(sec)+1)
        atleast([-x for x in ls],len(ls)-len(sec)-2)

        # Expansion at S=J_i=N(i)∩B gives |C(J_i)|>=2|J_i|.
        # H_i=C(N(i)∩A)∩A. The full closure contains C(J_i)∪H_i.
        # Its gap>=1 therefore requires |C(J_i)∩H_i|>=1+|H_i|-2|N(i)∩A|.
        H = set(A[i]).union(*(A[j] for j in A[i]))
        assert A[i]  # guarantees J_i proper
        atleast([OR(AND([D[i][b],D[b][z]]) for b in bs) for z in H],
                1+len(H)-2*len(A[i]))

    def inds(mask):
        while mask:
            t=mask & -mask
            yield t.bit_length()-1
            mask-=t

    root = [TRUE]*6+[FALSE]*q
    def addcut(i,S):
        row=root if i==k else D[i][:k]
        on=AND([*(row[j] for j in inds(S)),
                OR(row[j] for j in range(k) if not (S>>j)&1)])
        ls=[OR(D[j][z] for j in inds(S)) for z in range(n) if not (S>>z)&1]
        atleast(ls,S.bit_count(),on)
        cuts.add((i,S))

    # B-only retained rows are particularly useful; their closure is shared.
    for S in range(1,1<<q):
        if S.bit_count()>=4:
            for i in range(6): addcut(i,S<<6)

    try:
        while monotonic()<end:
            sat.conf_budget(1800)
            res=sat.solve_limited()
            if res is None: continue
            if not res: return "unsat",rounds,len(cuts)
            rounds+=1
            m=set(sat.get_model())
            rows=[sum(1<<j for j,x in enumerate(row) if x in m) for row in D]
            rows.append(63)
            bad=[]
            for i in [k,*range(6)]:
                U=rows[i]
                S=(U-1)&U
                while S:
                    C=S
                    for j in inds(S): C |= rows[j]
                    deficit=2*S.bit_count()-C.bit_count()
                    if deficit>0:
                        assert (i,S) not in cuts
                        bad.append((deficit,i,S))
                    S=(S-1)&U
            if not bad:
                masks=Counter(sum(1<<(b-6) for b in bs if rows[b]>>x&1) for x in ext)
                masks.pop(0,None)
                out=[list(inds(row & ((1<<k)-1))) for row in rows[:k]]
                gaps=[]
                for i in [k,*range(6)]:
                    U=rows[i]
                    C=U
                    for j in inds(U): C|=rows[j]
                    gaps.append(2*U.bit_count()-C.bit_count())
                assert gaps[0]==6-q and all(t in (1,2) for t in gaps)
                return "witness",out,dict(masks),gaps
            for _,i,S in sorted(bad,reverse=True)[:32]: addcut(i,S)
        return "limit",rounds,len(cuts)
    finally:
        sat.delete()

def fixed_tournaments():
    # Build labeled candidates with a variety of internal score sequences.
    rng=Random(17041)
    candidates=[]
    special=[{j for j in range(6) if (j-i)%7 in (1,2,4)} for i in range(6)]
    candidates.append(special)
    candidates.append([{(i+1)%6,(i+2)%6} for i in range(6)])
    candidates.append([set(row)-B for row in core[:6]])
    seen=set()
    for _ in range(500):
        rows=[set() for _ in range(6)]
        for i,j in combinations(range(6),2):
            u,v=(i,j) if rng.randrange(2) else (j,i)
            rows[u].add(v)
        if min(map(len,rows))<1: continue
        key=tuple(sorted((len(rows[i]),gap(rows,i)) for i in range(6)))
        if key not in seen:
            seen.add(key)
            candidates.append(rows)
    return candidates

start=monotonic()
stats=Counter()
for t,A in enumerate(fixed_tournaments()):
    if monotonic()-start>235: break
    ans=search(A,5,6,9)
    stats[ans[0]]+=1
    if ans[0]=="witness":
        print("A indices 0..5, B indices 6..10; core rows, masks, gaps:",ans,flush=True)
        break
    if t<4 or t%8==0: print(t,sorted(map(len,A)),ans,flush=True)
print("bounded-search outcomes:",dict(stats),flush=True)
```
