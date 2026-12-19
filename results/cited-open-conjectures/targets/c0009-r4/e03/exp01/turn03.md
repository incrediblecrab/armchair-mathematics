```python
from itertools import combinations, combinations_with_replacement
from bisect import bisect_right
from collections import Counter
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

start = monotonic()

def counts(n, blue):
    p = (0,6,1,5,2,4,3)
    def red(t):
        return sum(all(tuple(sorted((q[i],q[j]))) not in blue
                       for i,j in zip(t,t[1:]))
                   for q in combinations(range(n),7))
    return (red(p), red(tuple(6-i for i in p)),
            sum(all(e in blue for e in ((a,b),(b,c),(c,d),(a,d)))
                for a,b,c,d in combinations(range(n),4)))

# Independently verify the stated lower witness using Boolean reachability.
rows = ((16,31,16,31,31),(30,30,24,26,0),(31,13,13,13,13))
blue20 = set()
for i,j in combinations(range(20),2):
    a,x = divmod(i,5)
    b,y = divmod(j,5)
    if a==b:
        continue
    if b==a+1:
        blue = bool(rows[a][x] & (1<<y))
    elif (a,b)==(0,3):
        reach = {x}
        for layer in rows:
            reach = {z for t in reach for z in range(5) if layer[t] & (1<<z)}
        blue = y not in reach
    else:
        blue = True
    if blue:
        blue20.add((i,j))
print("20-vertex lower certificate:",counts(20,blue20),flush=True)

# Independent upper check: direct clauses on sorted subsets, all 60 cuts/words
# retained separately, and NO side/gap restrictions imposed on outside edges.
def formula(n):
    E = [[0]*n for _ in range(n)]
    for v,(i,j) in enumerate(combinations(range(n),2),1):
        E[i][j] = E[j][i] = v
    sat = Solver(name='cadical195')
    for a,b,c,d in combinations(range(n),4):
        sat.add_clause([-E[a][b],-E[b][c],-E[c][d],-E[a][d]])
    for a,b,c,d,e,f,g in combinations(range(n),7):
        sat.add_clause([E[a][g],E[b][g],E[b][f],E[c][f],E[c][e],E[d][e]])
        sat.add_clause([E[a][g],E[a][f],E[b][f],E[b][e],E[c][e],E[c][d]])
    if n==21:
        pool = IDPool(start_from=comb(n,2)+1)
        for row in E:
            sat.append_formula(CardEnc.atmost([x for x in row if x],12,
                               vpool=pool,encoding=EncType.seqcounter).clauses)
        sat.append_formula(CardEnc.atleast([E[i][j] for i,j in combinations(range(n),2)],
                           120,vpool=pool,encoding=EncType.cardnetwrk).clauses)
    return sat,E

cores = {}
for sources in combinations(range(1,13),6):
    S = set(sources)
    if any(2*sum(s<=k for s in S)<k for k in range(1,13)):
        continue
    for cut in range(13):
        order = tuple(range(cut,13))+tuple(range(cut))
        star = []
        forbidden = []
        for i,j in combinations(range(13),2):
            a,b = sorted((order[i],order[j]))
            if a==0:
                star.append((i,j))
            elif not (a in S and b not in S):
                forbidden.append((i,j))
        cores[sources,cut] = order.index(0),star,forbidden
assert len(cores)==1716

def assumptions(core, gs, E):
    v,star,forbidden = core
    pos = [i+bisect_right(gs,i) for i in range(13)]
    return ([E[pos[i]][pos[j]] for i,j in star]
            + [-E[pos[i]][pos[j]] for i,j in forbidden]
            + [-E[pos[v]][g+j] for j,g in enumerate(gs)])

previous = {key:{()} for key in cores}
gaps = {}
for m in range(9):
    sat,E = formula(13+m)
    tested = unknown = 0
    nxt = {}
    for key,old in previous.items():
        choices = range(14) if m<=1 else gaps[key]
        good = set()
        for gs in combinations_with_replacement(choices,m):
            if m and not all(gs[:i]+gs[i+1:] in old for i in range(m)
                             if i==0 or gs[i]!=gs[i-1]):
                continue
            if monotonic()-start>270:
                print("Independent check incomplete at level",m,"queries",tested,
                      "completed live cores",len(nxt),flush=True)
                raise SystemExit
            tested += 1
            sat.conf_budget(30000)
            res = sat.solve_limited(assumptions=assumptions(cores[key],gs,E))
            if res is not False:
                good.add(gs)
                unknown += res is None
                if m==8 and res is True:
                    model = set(sat.get_model())
                    blue = {(i,j) for i,j in combinations(range(21),2) if E[i][j] in model}
                    cert = counts(21,blue)
                    assert cert==(0,0,0)
                    print("COUNTEREXAMPLE:",key,gs,cert,sorted(blue),flush=True)
                    raise SystemExit
        if good:
            nxt[key] = good
            if m==1:
                gaps[key] = sorted(g for (g,) in good)
    sat.delete()
    print("outside",m,"direct SAT queries",tested,"retained",sum(map(len,nxt.values())),
          "undecided",unknown,"live cores",len(nxt),"seconds",round(monotonic()-start,1),
          flush=True)
    if m==1:
        print("gap histogram",sorted(Counter(map(len,gaps.values())).items()),
              "full layouts covered",sum(comb(len(g)+7,8) for g in gaps.values()),flush=True)
    previous = nxt
    if not previous:
        break
```
