```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# By the checked Hall argument there is a cycle factor. Choose one minimizing
# the number of cycles, then maximizing its decreasing list of cycle lengths.
# Label along its cycles; leave the partite classes unknown. A better factor
# obtained by permuting h successor edges gives a directly checkable clause.
V = tuple(range(15))
def lengths(succ):
    seen = 0
    sizes = []
    for u in V:
        if seen >> u & 1:
            continue
        x, n = u, 0
        while not (seen >> x & 1):
            seen |= 1 << x
            n += 1
            x = succ[x]
        sizes.append(n)
    return tuple(sorted(sizes, reverse=True))

def run(shape, budget):
    pool = IDPool()
    edge = {(x,y):pool.id() for x in V for y in V if x!=y}
    same = {p:pool.id() for p in combinations(V,2)}
    C = []
    def card(L,k):
        C.extend(CardEnc.atmost(L,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def eq(x,y):
        return same[min(x,y),max(x,y)]
    for x,y in same:
        a,b,e = edge[x,y],edge[y,x],eq(x,y)
        C.extend([[a,b,e],[-a,-b],[-a,-e],[-b,-e]])
    for x,y,z in combinations(V,3):
        a,b,c = eq(x,y),eq(x,z),eq(y,z)
        C.extend([[-a,-b,c],[-b,-c,a],[-c,-a,b]])
    flags=[]
    for x in V:
        E=[eq(x,y) for y in V if x!=y]
        card(E,2)
        card([-e for e in E],12)
        out=[edge[x,y] for y in V if x!=y]
        inc=[edge[y,x] for y in V if x!=y]
        if x==0:
            card(inc,2)
            card(out,10)
        else:
            f=pool.id()
            flags.append(f)
            for L in (out,inc):
                card(L,8)
                for c in CardEnc.atmost(L,bound=7,vpool=pool,encoding=EncType.seqcounter).clauses:
                    C.append([f,*c])
    card(flags,2)
    succ=[]
    for n in shape:
        l=len(succ)
        succ.extend([*range(l+1,l+n),l])
    for u in V: C.append([edge[u,succ[u]]])
    base=lengths(succ)
    def better(ls):
        return len(ls)<len(base) or (len(ls)==len(base) and ls>base)
    t0=monotonic()
    with Solver(name='cadical195',bootstrap_with=C) as S:
        for h in (2,3,4,5):
            nadded=0
            ders=[p for p in permutations(range(h)) if all(i!=j for i,j in enumerate(p))]
            for A in combinations(V,h):
                tails=[succ[x] for x in A]
                for p in ders:
                    T=[tails[j] for j in p]
                    if any(x==y for x,y in zip(A,T)): continue
                    s=succ.copy()
                    for x,y in zip(A,T): s[x]=y
                    ls=lengths(s)
                    if ls[-1]<3 or not better(ls): continue
                    S.add_clause([-edge[x,y] for x,y in zip(A,T)])
                    nadded+=1
            S.conf_budget(budget)
            ok=S.solve_limited()
            print(shape,'h',h,'new improving-factor clauses',nadded,
                  'result',ok,'sec',round(monotonic()-t0,2),flush=True)
            if ok is False: return
            if h==5 and ok:
                pos={x for x in S.get_model() if x>0}
                G=[sum(1<<y for y in V if x!=y and edge[x,y] in pos) for x in V]
                I=[y for y in V if G[y]&1]
                print('surviving orientation masks',G,'inneighbor case',
                      'same' if eq(*I) in pos else 'different',flush=True)

for shape in [(3,12),(12,3),(7,8),(3,3,3,3,3)]:
    run(shape,18000)
```
