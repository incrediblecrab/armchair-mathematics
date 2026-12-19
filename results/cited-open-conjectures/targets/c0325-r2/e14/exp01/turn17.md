```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool

def bits(t):
    while t:
        a=t&-t
        yield a.bit_length()-1
        t-=a

def flats(V):
    return V+tuple(p for i,j in combinations(range(10),2) for p in [(1<<i)|(1<<j)]
                   if not any(t&p==p for t in V))

def generators(V,F):
    # The two coordinate axes, or the five generating lines of a complete
    # pentagon. Only genuine automorphisms are used for orbit pruning.
    ps=[]
    if len(V)==2:
        for t in V:
            outside=list(bits(t&~(V[0]&V[1])))
            for a,b in zip(outside,outside[1:]):
                p=list(range(10)); p[a],p[b]=b,a
                ps.append(p)
    else:
        def ix(i,j): return (V[i]&V[j]).bit_length()-1
        for a in range(4):
            q=list(range(5)); q[a],q[a+1]=a+1,a
            p=list(range(10))
            for i,j in combinations(range(5),2): p[ix(i,j)]=ix(q[i],q[j])
            ps.append(p)
    for p in ps:
        assert sorted(p)==list(range(10))
        yield [F.index(sum(1<<p[i] for i in bits(t))) for t in F]

def orbits(V,F):
    # A has two exceptional doubles; B has one flat of size <=4
    # or two doubles. Exchange centers when they both have two flats.
    D=[j for j,t in enumerate(F) if t.bit_count()==2]
    two=[(i,j) for i,j in combinations(D,2) if not F[i]&F[j]]
    one=[(j,) for j,t in enumerate(F) if t.bit_count()<=4]
    def norm(a,b): return (b,a) if len(b)==2 and b<a else (a,b)
    pairs={norm(a,b) for a in two for b in one+two if not sum(F[i] for i in a)&sum(F[j] for j in b)}
    g=list(generators(V,F))
    reps=[]
    while pairs:
        seed=min(pairs); pairs.remove(seed); todo=[seed]; size=1
        while todo:
            a,b=todo.pop()
            for p in g:
                v=norm(tuple(sorted(p[i] for i in a)),tuple(sorted(p[j] for j in b)))
                if v in pairs:
                    pairs.remove(v); todo.append(v); size+=1
        reps.append((seed,size))
    return reps

def instance(V,F,ex):
    pool=IDPool(); c=[]
    def amo(v):
        c.extend([[-x,-y] for x,y in combinations(v,2)])
    def one(v): c.append(v); amo(v)
    def row(allowed):
        z=[pool.id() for _ in range(14)]
        one([z[d] for d in allowed])
        c.extend([[-z[d]] for d in range(14) if d not in allowed])
        return z
    even=range(0,14,2); odd=range(1,14,2)
    U=set(ex[0]+ex[1])
    X=[row(odd if j in U else even) for j in range(len(F))]
    S={p:X[j] for j,t in enumerate(F) for p in combinations(bits(t),2)}
    for a,G in enumerate(ex,10):
        hit={i:j for j in G for i in bits(F[j])}
        for i in range(10):
            S[i,a]=X[hit[i]] if i in hit else row(even if len(hit)==4 else range(14))
    ab=row(range(14)); S[10,11]=ab
    h=[pool.id() for _ in range(7)]; one(h)
    w=[pool.id() for _ in range(10)]; hab=pool.id(); one(w+[hab])
    for j in U:
        c.extend([[-w[i]] for i in bits(F[j])])
    for i,wi in enumerate(w):
        for d in range(14):
            c.extend(([-wi,-ab[d],S[i,10][d]],[-wi,-ab[d],S[i,11][d]]))
        c.append([wi]+S[i,10][::2]+S[i,11][::2])
    for r,hr in enumerate(h):
        d=2*r
        c.extend(([-hr,-ab[d],hab],[-hab,-hr,ab[d]]))
        for a in (10,11): one([S[i,a][d] for i in range(10)]+[hr])
        c.append([hr]+[x[d] for x in X])
        for i in range(10):
            inc=[X[j][d] for j,t in enumerate(F) if t>>i&1]
            amo(inc)
            for x in inc: c.extend(([-x,-S[i,10][d]],[-x,-S[i,11][d]]))
            c.append([-S[i,10][d],-S[i,11][d],w[i]])
    O={p:[pool.id() for _ in range(14)] for p in S}
    for p,o in O.items():
        for d,u in enumerate(o):
            v=o[d+1] if d<13 else -o[0]
            x=S[p][d]
            c.extend(([-x,u,v],[-x,-u,-v],[x,-u,v],[x,u,-v]))
    for i,j,k in combinations(range(12),3):
        for u,v,w0 in zip(O[i,j],O[j,k],O[i,k]): c.extend(([-u,-v,w0],[u,v,-w0]))
        for d in even:
            x,y,z=S[i,j][d],S[j,k][d],S[i,k][d]
            if len({x,y,z})>1: c.extend(([-x,-y,z],[-x,-z,y],[-y,-z,x]))
    # Always choose a regular largest flat (at most one 4-pencil is
    # exceptional in the pentagon). Rotate it to slot zero.
    j=max((j for j in range(len(F)) if j not in U),key=lambda j:F[j].bit_count())
    c.extend(([X[j][0]],[O[0,1][0]]))
    return c,h,X,S

start=monotonic()
for V in [(31,1008),(71,153,298,564,960)]:
    F=flats(V); reps=orbits(V,F); hist=Counter(); alive=[]
    print("b=10",V,"exceptional-pattern orbits",len(reps),"raw patterns",sum(v for _,v in reps),flush=True)
    for (a,b),size in reps:
        c,h,X,S=instance(V,F,(a,b))
        with Solver(name='cadical195',bootstrap_with=c) as solver:
            for r in range(4):
                # Reflect cyclic order about the distinguished regular direction.
                solver.conf_budget(200000)
                res=solver.solve_limited(assumptions=[h[r]])
                hist[str(res)]+=1
                if res is not False:
                    alive.append((tuple(F[j] for j in a),tuple(F[j] for j in b),r,res))
                    if res and hist['True']==1:
                        model=set(solver.get_model())
                        print("coupled sweep witness",alive[-1],
                              "regular classes",[[f for f,x in zip(F,X) if x[d] in model] for d in range(0,14,2)],
                              "finite red rays",[[next(i for i in range(10) if S[i,z][2*d] in model)
                              for d in range(7) if d!=r] for z in (10,11)],flush=True)
    print("split results",dict(hist),"not excluded",alive,"elapsed",round(monotonic()-start,1),flush=True)
```
