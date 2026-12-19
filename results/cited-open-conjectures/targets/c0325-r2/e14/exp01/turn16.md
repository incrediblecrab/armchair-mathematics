```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

Vs=[
 (19,37,73,142,1008),(19,37,78,1008),(31,1008),
 (35,44,69,74,145,278,536,992),(35,44,69,90,134,273,532,992),
 (35,44,70,137,277,538,992),(35,44,70,149,282,992),
 (35,69,137,286,992),(35,69,138,278,537,992),
 (7,82,100,156,298,561,960),(67,76,112,149,282,553,960),
 (71,153,298,564,960)]
def bits(t):
    while t:
        a=t&-t
        yield a.bit_length()-1
        t-=a

# Work in the dual affine chart with six red marks and h at infinity.
# Extend the blue sweep by BOTH finite reds A,B. A gap slot is only a
# bin, not an assertion that distinct crossings in that gap coincide.
def problem(V):
    n=10; A=n; B=n+1
    P=list(combinations(range(n+2),2))
    F=V+tuple(f for i,j in combinations(range(n),2) for f in [(1<<i)|(1<<j)]
              if all(t&f!=f for t in V))
    L={p:j for j,f in enumerate(F) for p in combinations(bits(f),2)}
    pool=IDPool(); c=[]
    def amo(v):
        if len(v)<7: c.extend([[-x,-y] for x,y in combinations(v,2)])
        else: c.extend(CardEnc.atmost(v,1,vpool=pool,encoding=EncType.seqcounter).clauses)
    def one(v):
        c.append(v); amo(v)
    def row():
        v=[pool.id() for _ in range(14)]
        one(v); return v
    X=[row() for f in F]
    S={p:X[L[p]] if p in L else row() for p in P}
    h=[pool.id() for _ in range(7)]
    one(h)
    ab=S[A,B]
    # w[i] means A,B,i are collinear. AB receives a unique witness
    # (a blue OR h), even if AB itself has a red marked direction.
    w=[pool.id() for i in range(n)]
    amo(w)
    hab=pool.id()
    for r in range(7):
        c.extend(([-h[r],-ab[2*r],hab],[-hab,-h[r],ab[2*r]]))
    one(w+[hab])
    for i,wi in enumerate(w):
        for d in range(14):
            c.extend(([-wi,-ab[d],S[i,A][d]],[-wi,-ab[d],S[i,B][d]]))
        c.append([wi]+S[i,A][::2]+S[i,B][::2])
    for r,hr in enumerate(h):
        d=2*r
        for a in (A,B):
            v=[S[i,a][d] for i in range(n)]
            one(v+[hr])
        # Every red infinity mark witnesses a blue secant.
        c.append([hr]+[x[d] for x in X])
        for i in range(n):
            inc=[X[j][d] for j,f in enumerate(F) if f>>i&1]
            amo(inc)
            for x in inc: c.extend(([-x,-S[i,A][d]],[-x,-S[i,B][d]]))
            c.append([-S[i,A][d],-S[i,B][d],w[i]])
            c.append([-S[i,A][d],-S[i,B][d],ab[d]])
            c.append([-ab[d],-S[i,A][d],S[i,B][d]])
            c.append([-ab[d],-S[i,B][d],S[i,A][d]])
    ex=[[pool.id() for f in F] for a in (A,B)]
    for j,f in enumerate(F):
        for d in range(14):
            if d%2:
                c.append([-X[j][d],ex[0][j],ex[1][j]])
                for a in (A,B):
                    for i in bits(f):
                        c.append([-X[j][d],-ex[a-A][j],S[i,a][d]])
            else:
                c.extend(([-X[j][d],-ex[0][j]],[-X[j][d],-ex[1][j]]))
    for i in range(n):
        inc=[j for j,f in enumerate(F) if f>>i&1]
        amo([ex[a][j] for a in (0,1) for j in inc]+[w[i]])
    # At least three exceptional directions (Ungar); each center can
    # use at most four blue labels outside its six distinct red rays.
    pat=[(i,) for i,f in enumerate(F) if f.bit_count()<=4]
    doubles=[i for i,f in enumerate(F) if f.bit_count()==2]
    two=[(i,j) for i,j in combinations(doubles,2) if not F[i]&F[j]]
    for a,opts in enumerate((two,pat+two)):
        v=[pool.id() for g in opts]; one(v)
        for j,y in enumerate(ex[a]):
            inc=[x for x,g in zip(v,opts) if j in g]
            c.append([-y]+inc)
            c.extend([[-x,y] for x in inc])
    # Each pair reverses in its unique slot. Transitivity is imposed at
    # every cut. This is necessary even for gaps containing several slopes.
    O={p:[pool.id() for d in range(14)] for p in P}
    for p,o in O.items():
        for d,u in enumerate(o):
            v=o[d+1] if d<13 else -o[0]
            x=S[p][d]
            c.extend(([-x,u,v],[-x,-u,-v],[x,-u,v],[x,u,-v]))
    for i,j,k in combinations(range(n+2),3):
        for u,v,w0 in zip(O[i,j],O[j,k],O[i,k]):
            c.extend(([-u,-v,w0],[u,v,-w0]))
    j=max(range(len(F)),key=lambda j:F[j].bit_count())
    c.extend(([X[j][0],X[j][1]],[O[0,1][0]]))
    # With the largest flat in slot 0 (respectively gap 1), reverse
    # cyclic order about that slot to halve the possible h locations.
    for r in range(7):
        if r>3: c.append([-X[j][0],-h[r]])
        if r>4: c.append([-X[j][1],-h[r]])
    return c,F,X,h,ex,S

start=monotonic()
for i,V in enumerate(Vs):
    c,F,X,h,ex,S=problem(V)
    # Split by h slot, making all unresolved cases individually visible.
    hist=Counter(); alive=[]
    with Solver(name='cadical195',bootstrap_with=c) as solver:
        for r,v in enumerate(h):
            solver.conf_budget(18000)
            res=solver.solve_limited(assumptions=[v])
            hist[str(res)]+=1
            if res is not False: alive.append(r)
            if res and hist["True"]==1:
                model=set(solver.get_model())
                print("sample coupled sweep",i,r,
                      "regular classes",[[f for f,x in zip(F,X) if x[d] in model] for d in range(0,14,2)],
                      "exceptional through A,B",[[f for f,x in zip(F,y) if x in model] for y in ex],
                      "A,B red-ray labels",[[next(j for j in range(10) if S[j,a][2*t] in model)
                      for t in range(7) if t!=r] for a in (10,11)],flush=True)
    print("b=10 joint 12-point sweep",i,V,dict(hist),"h slots not excluded",alive,
          "elapsed",round(monotonic()-start,1),flush=True)
```
