```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

# Blue skeletons of W_B<=35 from the exterior-point sweep in turn 5.
Vs={
4:[(14,131,184,265,276,354,549,584,1105,1920),(28,41,134,240,275,292,546,581,1098,1920),(28,73,133,170,208,262,304,531,612,1057,1090,1920),(28,133,202,262,368,531,548,1065,1092,1920),(28,135,240,273,298,324,545,578,1097,1920),(131,156,224,293,338,554,1097,1920)],
5:[(67,76,112,133,154,262,529,546,1044,1065,1984),(67,76,112,134,152,265,292,530,1045,1066,1984),(67,76,112,134,277,290,538,1065,1984),(67,76,133,146,262,280,521,564,1041,1066,1984),(67,76,133,154,273,290,553,1076,1984),(67,76,133,170,262,304,530,545,1049,1060,1984),(67,76,133,186,262,521,532,1041,1060,1984),(67,76,134,152,265,554,1077,1984),(67,84,134,176,274,293,537,1066,1984),(67,88,137,146,270,546,1077,1984),(67,88,137,178,270,533,552,1057,1984),(67,88,137,178,270,533,552,1060,1984),(67,88,142,277,553,1074,1984),(67,112,133,168,265,292,529,546,1054,1984),(70,120,139,148,268,529,1042,1061,1984)],
6:[(35,44,69,74,134,152,265,276,529,1042,2016),(35,44,69,74,134,274,532,1049,2016),(35,44,69,82,134,152,265,276,522,529,2016),(35,44,69,82,134,152,265,276,522,1041,2016),(35,44,69,82,134,266,532,1049,2016),(35,44,69,90,134,265,276,529,2016),(35,44,69,90,134,265,529,1044,2016),(35,44,70,137,277,538,2016),(35,56,73,82,142,277,2016),(35,69,137,273,542,2016),(35,69,138,268,534,1049,2016),(63,2016)],
7:[(19,28,37,42,70,137,2032),(19,28,37,42,70,2032),(19,28,37,70,137,266,2032),(19,28,37,70,137,2032),(19,37,70,137,266,524,2032),(19,37,70,137,266,2032),(19,37,73,142,2032),(19,37,78,2032),(31,2032)]}

def bits(t):
    return [i for i in range(11) if t>>i&1]

def problem(V):
    n=11
    pairs=list(combinations(range(n),2))
    F=tuple(V)+tuple(t for i,j in pairs for t in [(1<<i)|(1<<j)] if not any(t&f==t for f in V))
    L={p:l for l,f in enumerate(F) for p in combinations(bits(f),2)}
    p=IDPool()
    c=[]
    def amo(v):
        if len(v)<=6: c.extend([[-x,-y] for x,y in combinations(v,2)])
        else: c.extend(CardEnc.atmost(v,1,vpool=p,encoding=EncType.seqcounter).clauses)
    def one(v): c.append(v); amo(v)
    # Seven marked directions in cyclic order alternating with seven
    # gaps. Exceptional secants have pairwise disjoint blue point sets;
    # all exceptional reversals in one gap hence commute.
    x=[[p.id() for _ in range(14)] for f in F]
    e=[p.id() for f in F]
    for j,row in enumerate(x):
        one(row)
        for t in range(14): c.append([-row[t],e[j] if t%2 else -e[j]])
    for i in range(n):
        inc=[j for j,f in enumerate(F) if f>>i&1]
        amo([e[j] for j in inc])
        for t in range(0,14,2): amo([x[j][t] for j in inc])
    c.extend(CardEnc.atleast(e,3,vpool=p,encoding=EncType.seqcounter).clauses)
    # Each finite red center is already on six distinct obligatory
    # red-direction rays with a blue. At most five other blues remain.
    col=[[p.id(),p.id()] for f in F]
    for j,(a,b) in enumerate(col): c.extend(([-e[j],a,b],[-a,e[j]],[-b,e[j]],[-a,-b]))
    for h in range(2):
        bad=[]
        def rec(i,u,I):
            for j in range(i,len(F)):
                if u&F[j]: continue
                v=u|F[j]; J=I+[j]
                if v.bit_count()>5:
                    if all(v.bit_count()-F[z].bit_count()<=5 for z in J):
                        c.append([-col[z][h] for z in J])
                else: rec(j+1,v,J)
        rec(0,0,[])
    # Order immediately before each of the 14 slots. Each pair changes
    # its order at its flat's slot and is reversed after the last slot.
    orders={q:[p.id() for t in range(14)] for q in pairs}
    for q,row in orders.items():
        for t,a in enumerate(row):
            b=row[t+1] if t<13 else -row[0]
            z=x[L[q]][t]
            c.extend(([-z,a,b],[-z,-a,-b],[z,-a,b],[z,a,-b]))
    for a,b,d in combinations(range(n),3):
        for u,v,w in zip(orders[a,b],orders[b,d],orders[a,d]):
            c.extend(([-u,-v,w],[u,v,-w]))
    # Rotate the distinguished largest secant to the first regular slot
    # or first gap. Reflect the projection coordinate to fix one pair.
    j=V.index(max(V,key=int.bit_count))
    c.extend(([x[j][0],x[j][1]],[orders[0,1][0]]))
    return c,F,x

start=monotonic()
for k,V0 in Vs.items():
    hist=Counter(); alive=[]
    for i,V in enumerate(V0):
        c,F,x=problem(V)
        with Solver(name='cadical195',bootstrap_with=c) as solver:
            solver.conf_budget(18000)
            res=solver.solve_limited()
            hist[str(res)]+=1
            if res is not False:
                alive.append(i)
                if res:
                    model=set(solver.get_model())
                    groups=[tuple(f for f,row in zip(F,x) if row[t] in model) for t in range(14)]
                    if hist['True']==1: print("first sweep",k,i,groups,flush=True)
    print("b=11, seven red+h collinear, largest blue pencil",k,dict(hist),
          "not excluded",alive,"elapsed",round(monotonic()-start,1),flush=True)
```
