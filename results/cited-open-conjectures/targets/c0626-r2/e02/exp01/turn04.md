```python
from itertools import product, combinations
from functools import lru_cache
from collections import defaultdict
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

cases = [
    ((0,15,15,15,15,15,15,0), (3,33,33,33,33,33,33,3),
     ["00000000","00000001","00000010","00011000","10000001"]),
    ((0,15,15,14,15,14,14,1), (3,33,33,31,33,31,31,5),
     ["00000000","00000001","10000000","10000001"]),
]

# Normalize each bulk tag to zero: this is exact for even local lengths.
# A state is (population, singleton-direction mask). L[j] is the bitset
# of actually attainable tag XORs at local length 2*j.
local = {}
for b in range(34):
    for m in range(8):
        if b == 0 and m: continue
        a = b + m.bit_count()
        if a > 33: continue
        L = [0]*17
        for sub in range(8):
            if sub & ~m: continue
            h = sub.bit_count()
            tag = (1 if sub&1 else 0) ^ (2 if sub&2 else 0) ^ (3 if sub&4 else 0)
            for j in range((h+1)//2, min(16,(h+b)//2)+1):
                L[j] |= 1<<tag
        if L[16]&1: continue
        y = next(j-1 for j in range(1,17) if not (L[j]&1))
        local[a,m] = y,tuple(L)

def witnesses(top):
    def face(bounds):
        out = defaultdict(list)
        for u in product(*(range(a//2+1) for a in bounds)):
            h = sum(u)
            if h<=48 and h%16==0:
                out[h,(u[1]+u[3])%16,(u[2]+u[3])%16].append(u)
        return out
    left,right = face(top[:4]),face(top[4:])
    return [u+v for (h,y,z),us in left.items() for u in us
            for v in right.get((48-h,-y%16,-z%16),())]

def run(Y,amax,T):
    dom = [[s for s,(y,L) in local.items()
            if s[0]<=a and y<=b and int(s[1].bit_count()>=2)==int(t)]
           for a,b,t in zip(amax,Y,T)]
    top = tuple(max(s[0] for s in d) for d in dom)
    slack = sum(top)-191
    dom = [[s for s in d if s[0]>=a-slack] for a,d in zip(top,dom)]
    W = witnesses(top)
    pool = IDPool()
    fresh = pool.id
    clauses = []
    X = [[fresh() for _ in d] for d in dom]
    for row in X:
        clauses.append(row)
        clauses.extend([-a,-b] for a,b in combinations(row,2))

    # Unary deficits; one selected state forces exactly the needed lower
    # bound on the number of true deficit indicators.
    deficits = []
    for a,d,row in zip(top,dom,X):
        for k in range(1,1+a-min(s[0] for s in d)):
            q = fresh()
            deficits.append(q)
            clauses.extend([-x,q] for x,s in zip(row,d) if a-s[0]>=k)
    if len(deficits)>slack:
        clauses.extend(CardEnc.atmost(deficits,bound=slack,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)

    # GL(2,2) permits arbitrary permutations of the three directions.
    # Canonically order the first appearances of singleton directions
    # and of missing directions in two-singleton states.
    earlier = [[],[],[]]
    for d,row in zip(dom,X):
        now = [[],[],[]]
        for x,(_,m) in zip(row,d):
            k = m if m.bit_count()==1 else (7^m if m.bit_count()==2 else 0)
            if k:
                i = k.bit_length()-1
                if i: clauses.append([-x]+earlier[i-1])
                now[i].append(x)
        for i in range(3): earlier[i].extend(now[i])

    # None=false, 0=true, positive integer=SAT literal. Forward
    # implications suffice: an avoiding state assignment can set every
    # auxiliary to its exact reachability value.
    @lru_cache(None)
    def disj(xs):
        if not xs: return None
        if len(xs)==1: return xs[0]
        q = fresh()
        clauses.extend([-x,q] for x in xs)
        return q

    @lru_cache(None)
    def layer(i,j):
        out = []
        for tag in range(4):
            xs = tuple(x for x,s in zip(X[i],dom[i]) if local[s][1][j]>>tag&1)
            out.append(0 if len(xs)==len(dom[i]) else disj(xs))
        return tuple(out)

    @lru_cache(None)
    def join(u,v):
        out = []
        for t in range(4):
            ways = set()
            for a,x in enumerate(u):
                y = v[t^a]
                if x is None or y is None: continue
                ways.add(tuple(sorted({z for z in (x,y) if z})))
            if () in ways: q = 0
            elif not ways: q = None
            elif all(len(w)==1 for w in ways):
                q = disj(tuple(sorted(w[0] for w in ways)))
            else:
                q = fresh()
                clauses.extend([-x for x in w]+[q] for w in ways)
            out.append(q)
        return tuple(out)

    @lru_cache(None)
    def half(i,u):
        return join(join(layer(i,u[0]),layer(i+1,u[1])),
                    join(layer(i+2,u[2]),layer(i+3,u[3])))
    for w in W:
        u,v = half(0,w[:4]),half(4,w[4:])
        for x,y in zip(u,v):
            if x is not None and y is not None:
                clauses.append([-z for z in (x,y) if z])

    start = monotonic()
    with Solver(name="g4",bootstrap_with=clauses) as solver:
        sat = solver.solve()
        model = set(solver.get_model()) if sat else set()
    print("T",T,"top",top,"slack",slack,"even vectors",len(W),
          "avoider",sat,"seconds",round(monotonic()-start,2),flush=True)
    if sat:
        states = tuple(next(s for s,x in zip(d,row) if x in model)
                       for d,row in zip(dom,X))
        hits = 0
        for w in W:
            reach = {0}
            for s,j in zip(states,w):
                reach = {a^b for a in reach for b in range(4) if local[s][1][j]>>b&1}
            hits += 0 in reach
        assert hits==0 and sum(a for a,m in states)>=191
        print("  independently checked even-screen survivor (A,mask):",states,flush=True)
    return sat

for Y,A,Ts in cases:
    print("joint box",Y,flush=True)
    results = [run(Y,A,T) for T in Ts]
    print("surviving marked-support orbits:",[t for t,r in zip(Ts,results) if r],flush=True)
```
