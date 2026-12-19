```python
from itertools import combinations
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Test whether the degree-17 case can already be excluded by its necessary
# minimum blue degree of seven. Keep the true AP clauses as well as redundant
# capacities derived by four successive extremal-edge stripping rounds.
def problem(n, forbid_clique, minblue):
    E = list(combinations(range(n), 2))
    ix = {e:i for i,e in enumerate(E,1)}  # true = blue in this run
    F = []
    top = len(E)
    def fresh():
        nonlocal top
        top += 1
        return top
    def atmost(ls,b):
        nonlocal top
        if b < 0:
            F.append([])
        elif len(ls)>b:
            enc = CardEnc.atmost(ls,b,top_id=top,encoding=EncType.seqcounter)
            top = enc.nv
            F.extend(enc.clauses)
    def OR(ls):
        if len(ls)==1: return ls[0]
        z=fresh()
        F.extend([[-p,z] for p in ls])
        F.append([-z]+ls)
        return z
    def AND(x,y):
        z=fresh()
        F.extend(([-z,x],[-z,y],[z,-x,-y]))
        return z

    if forbid_clique:
        F.extend([ix[e] for e in combinations(S,2)]
                 for S in combinations(range(n),5))
    F.extend([-ix[a,f],-ix[b,f],-ix[b,e],-ix[c,e],-ix[c,d]]
             for a,b,c,d,e,f in combinations(range(n),6))
    prev=ix
    vacancies=[]
    for h in range(4):
        nxt={}
        for v in range(n):
            es=([(a,v) for a in range(v)] if h%2==0 else
                [(v,b) for b in range(n-1,v,-1)])
            es=[e for e in es if e in prev]
            if not es: continue
            seen=prev[es[0]]
            for e in es[1:]:
                if h==3:
                    F.append([-seen,-prev[e]])
                else:
                    nxt[e]=AND(seen,prev[e])
                seen=OR([seen,prev[e]])
            vacancies.append(-seen)
        prev=nxt
    assert len(vacancies)==4*n-10
    # Every nonempty bucket strips exactly one edge; none may remain.
    # minblue*n/2 is a lower bound on the number of stripped edges.
    atmost(vacancies,len(vacancies)-(n*minblue+1)//2)
    for v in range(n):
        inc=[i for e,i in ix.items() if v in e]
        atmost([-u for u in inc],n-1-minblue)
        atmost(inc,minblue + (2*len(vacancies)-n*minblue))
    return E,ix,F

start=monotonic()
for n,minblue,k5,budget in [(25,7,False,180000),(25,7,True,500000),
                            (26,7,True,500000),(25,6,True,400000)]:
    E,ix,F=problem(n,k5,minblue)
    with Solver(name='cadical195',bootstrap_with=F) as s:
        s.conf_budget(budget)
        t=monotonic()
        r=s.solve_limited()
        print("n,minblue,forbid red K5,clauses,status,seconds:",
              n,minblue,k5,len(F),r,round(monotonic()-t,2),flush=True)
        if r is True:
            M=set(s.get_model())
            B={e for e in E if ix[e] in M}
            redK=sum(all(e not in B for e in combinations(S,2))
                     for S in combinations(range(n),5))
            blueP=sum(all(e in B for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                      for a,b,c,d,e,f in combinations(range(n),6))
            print("red K5, blue AP6, blue degrees:",redK,blueP,
                  dict(Counter(sum(v in e for e in B) for v in range(n))),flush=True)
            if redK==blueP==0:
                print("lex red mask:",hex(sum(1<<i for i,e in enumerate(E) if e not in B)),flush=True)
    if monotonic()-start>180: break
```
