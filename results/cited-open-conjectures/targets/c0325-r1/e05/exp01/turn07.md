```python
# Sweep a smaller, projectively equivalent instance: if six reds are parallel,
# send their common dual line (six reds and p) to infinity. Only 11 finite
# points remain: X,Y (red) and nine blues. Sweep their projection order through
# half a rotation, starting with the direction p. Each stage reverses disjoint
# contiguous blocks. This tests all blue skeletons, not just a chosen grid.
from itertools import combinations
from collections import Counter
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

N = 11
X, Y = 0, 1
B = tuple(range(2, N))
pairs = list(combinations(range(N), 2))
trips = list(combinations(range(N), 3))

# Outside p and the six marked red directions, X and Y each have exactly
# three remaining blue incidences. Each needs a block with >=2 blues.
# Separate disjoint unmarked events. If XY itself is unmarked, its block
# must contain exactly one blue and consumes the singleton for both anchors.
patterns = [
    ("p", (3,), (3,)), ("marked", (3,), (3,)),
    ("ordinary", (2,), (2,)),
    ("p", (3,), (2,1)), ("marked", (3,), (2,1)),
    ("p", (2,1), (2,1)), ("marked", (2,1), (2,1)),
]

def formula(xy, xs, ys):
    pool = IDPool()
    v = lambda *k: pool.id(k)
    F = []
    def card(lits, k, gate=None):
        if k == 0:
            clauses = [[-z] for z in lits]
        elif k == len(lits):
            clauses = [[z] for z in lits]
        elif k == 1:
            clauses = [list(lits)] + [[-a,-b] for a,b in combinations(lits,2)]
        else:
            clauses = CardEnc.equals(lits=list(lits), bound=k, vpool=pool,
                                     encoding=EncType.seqcounter).clauses
        F.extend(([-gate]+c if gate is not None else c) for c in clauses)
    roles = [(0,k) for k in xs] + [(1,k) for k in ys]
    if xy == "ordinary":
        roles.append((2,1))
    L = 1+6+len(roles)
    def hit(t,i,j):
        return v("c",t,min(i,j),max(i,j))
    def order(t,i,j):
        return v("o",t,i,j)
    def role(t,r):
        return v("role",t,r)
    for t in range(1,L):
        card([role(t,r) for r in range(-1,len(roles))],1)
    for r in range(len(roles)):
        card([role(t,r) for t in range(1,L)],1)
    for i,j in pairs:
        card([hit(t,i,j) for t in range(L)],1)
        if i >= 2 or (i,j)==(0,1):
            F.append([order(0,i,j)])
        for t in range(L):
            a,c,b = order(t,i,j),hit(t,i,j),order(t+1,i,j)
            F.extend([[-a,-c,-b],[-a,c,b],[a,-c,b],[a,c,-b]])
    for t in range(L+1):
        for i,j,k in trips:
            a,b,c = order(t,i,j),order(t,j,k),order(t,i,k)
            F.extend([[-a,-b,c],[a,b,-c]])
            if t==L:
                continue
            a,b,c = hit(t,i,j),hit(t,j,k),hit(t,i,k)
            F.extend([[-a,-b,c],[-a,-c,b],[-b,-c,a]])
    F.append([hit(0,X,Y) if xy=="p" else -hit(0,X,Y)])
    for i in B:
        for a in (X,Y):
            F.append([-hit(0,a,i)])
    # g[a,i] means the pair meets at one of the six marked red directions.
    def g(a,i):
        return v("marked-pair",a,i)
    for t in range(1,L):
        special = role(t,-1)
        for a in (X,Y):
            card([hit(t,a,i) for i in B],1,special)
            for i in B:
                F.extend([[-hit(t,a,i),-special,g(a,i)],
                          [-hit(t,a,i),special,-g(a,i)]])
        F.append([-special]+[hit(t,i,j) for i,j in combinations(B,2)])
        if xy != "marked":
            F.append([-special,-hit(t,X,Y)])
        for r,(a,k) in enumerate(roles):
            h = role(t,r)
            for z in (X,Y):
                card([hit(t,z,i) for i in B],k if a==2 or a==z else 0,h)
            F.append([-h,hit(t,X,Y) if a==2 else -hit(t,X,Y)])
            for i,j in combinations(B,2):
                # No free blue-only crossing at an unmarked direction.
                F.append([-h,-hit(t,i,j),hit(t,min(a,1),i)])
    for i in B:
        witnesses = [g(X,i),g(Y,i)]
        if xy=="ordinary":
            for t in range(1,L):
                w=v("xy-witness",t,i)
                F.extend([[-w,hit(t,X,Y)],[-w,hit(t,X,i)]])
                witnesses.append(w)
        F.append(witnesses)
    # Parallel blue classes at p may be large, but six already exhausts
    # the budget of a blue outside that class (it needs two opposite reds).
    for seven in combinations(B,7):
        F.append([-hit(0,seven[0],j) for j in seven[1:]])
    return pool,F,L,hit,role

def decode(model,L,hit):
    pos=set(z for z in model if z>0)
    out=[]
    for t in range(L):
        rem=set(range(N)); blocks=[]
        while rem:
            i=min(rem);rem.remove(i)
            block=[i]+[j for j in sorted(rem) if hit(t,i,j) in pos]
            rem.difference_update(block)
            if len(block)>1: blocks.append(block)
        out.append(blocks)
    return out

# Each branch is the initial placement of X,Y among the ordered blues.
# Initial total-order reversal followed by swapping X,Y is a symmetry
# only when the two ordinary profiles agree. Use it only in that case.
# Proofs are replayable by generating the same clauses and unit assumptions;
# the digest identifies the exact list of excluded branches, not a DRAT proof.
end=monotonic()+253
solvers=[]
for args in patterns:
    pool,F,L,hit,role=formula(*args)
    s=Solver(name="cadical195",bootstrap_with=F)
    jobs=[]
    for i,j in combinations(range(N),2):
        if args[1]==args[2] and (i,j)>(N-1-j,N-1-i):
            continue
        seq=list(B);seq.insert(i,X);seq.insert(j,Y)
        ass=[pool.id(("o",0,a,b))*(1 if seq.index(a)<seq.index(b) else -1)
             for a in (X,Y) for b in B]
        jobs.append((i,j,ass))
    solvers.append((s,jobs,L,hit))
    print("instance",args,"variables",pool.top,"clauses",len(F),"initial orders",len(jobs),flush=True)

# Interleave cases, escalating the conflict allowance, rather than spending
# the whole run on one hard initial order. Never count UNKNOWN as UNSAT.
dead=[[] for _ in patterns]
survivor=None
for budget in (300,1500,6500,30000,120000,500000):
    for at in range(55):
        for k,(s,jobs,L,hit) in enumerate(solvers):
            if monotonic()>end or survivor: break
            if at>=len(jobs) or jobs[at] is None: continue
            i,j,ass=jobs[at]
            s.conf_budget(budget)
            ans=s.solve_limited(assumptions=ass)
            if ans is False:
                dead[k].append((i,j));jobs[at]=None
            elif ans is True:
                blocks=decode(s.get_model(),L,hit)
                survivor=(patterns[k],(i,j),blocks)
                break
        if monotonic()>end or survivor:break
    print("budget",budget,"UNSAT counts",[len(d) for d in dead],flush=True)
    if monotonic()>end or survivor or all(all(j is None for j in z[1]) for z in solvers):break
for k,(s,jobs,L,hit) in enumerate(solvers):
    d=sorted(dead[k])
    print(patterns[k],"excluded",len(d),"of",len(jobs),"placement digest",
          sha256(repr(d).encode()).hexdigest()[:16],
          "remaining",[(t[0],t[1]) for t in jobs if t][:12])
    s.delete()
print("first complete abstract sweep (not yet a real realization):",survivor)
```
