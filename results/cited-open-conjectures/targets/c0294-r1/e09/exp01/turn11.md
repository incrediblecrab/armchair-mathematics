```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

W = (0,1,4,11,25,35,34)
def scores(pre=(), lo=-6, left=15, target=0, budget=39):
    if left == 0:
        if target == 0:
            yield pre
        return
    for x in range(lo,7):
        rem = target-x
        if W[abs(x)] <= budget and (left-1)*x <= rem <= 6*(left-1):
            yield from scores(pre+(x,),x,left-1,rem,budget-W[abs(x)])
X = list(scores())
def high(x,t):
    return sum(x[15-t:])
def holes(t):
    return min(2*t,2*(15-t),10)
print("All oriented score multisets, cost <40:",len(X),
      "by maximum magnitude:",sorted(Counter(max(-x[0],x[-1]) for x in X).items()))

# For a Hall obstruction let I be the intersection of tails and forbidden
# heads, h=|I|, and Q the smaller exclusive side, of size q. Reverse arcs
# if necessary so Q sends all existing arcs to the opposite side and to I.
# If h=3 the class containing I is full and cannot supply any crossing
# holes for Q. Thus at most four classes can each supply two holes.
hall = []
for x in X:
    y = x[::-1]
    for h in (1,2,3):
        for q in range(9-h):
            if q and y[q-1] < 6-(q+h-2):
                continue
            if y[q+h-1] < 6-(q+h-1):
                continue
            m = min(holes(q),8 if h==3 else 10)
            if 2*high(x,q) >= q*(15-q)-m-2*q*(h-1):
                hall.append((x,h,q))
print("Hall witnesses surviving necessary inequalities:",len(hall),hall[:2],flush=True)

# Turns 8-9 force the pair directions of a minimum factor with >=3
# cycles to be transitive. Both its first and last cycles must satisfy
# the scored cut inequality, with opposite signs in the SAME score vector.
def orders(n):
    if n==0:
        yield ()
    for t in range(3,n+1):
        for tail in orders(n-t):
            yield (t,)+tail
def required(t):
    return t*(15-t)-3*holes(t)
multi = [s for s in orders(15) if len(s)>=3]
live = [(x,s) for x in X for s in multi
        if 2*high(x,s[0])>=required(s[0])
        and -2*sum(x[:s[-1]])>=required(s[-1])]
print("ordered factor length lists with >=3 cycles:",len(multi),
      "surviving (profile,order) pairs:",len(live),live[:2],flush=True)

def replay(F, proof):
    n = 0
    digest = sha256()
    with Minisat22(bootstrap_with=F) as db:
        for line in list(proof)+["0"]:
            words = line.split()
            if words[0]=="d":
                continue
            nums = list(map(int,words))
            assert nums[-1]==0 and 0 not in nums[:-1]
            c = nums[:-1]
            assert not db.propagate(assumptions=[-u for u in c])[0]
            digest.update((" ".join(words)+"\n").encode())
            n += 1
            if not c or not db.add_clause(c,no_return=False):
                return n,digest.hexdigest()[:16]
    raise AssertionError("no contradiction")

# Finish the two-cycle branch for the entire cost domain, not only the
# unique exceptional root. Every forbidden reconnection is verified as
# an actual directed Hamilton cycle by following its successor function.
for q in range(3,8):
    p = 15-q
    pool,F = IDPool(),[]
    def cap(xs,k):
        if k<len(xs):
            F.extend(CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    P,N,H = [[[pool.id() for j in range(p)] for i in range(q)] for _ in range(3)]
    nxt = {u:(u+1)%q if u<q else q+(u-q+1)%p for u in range(15)}
    arc = {}
    for i in range(q):
        for j in range(p):
            x,y,h = P[i][j],N[i][j],H[i][j]
            arc[i,q+j],arc[q+j,i] = x,y
            F.extend(([x,y,h],[-x,-y],[-x,-h],[-y,-h],[-h,H[0][0]]))
    def forbid(*steps):
        succ = dict(nxt)
        for u,v in steps:
            succ[u] = v
        path,u = set(),0
        while u not in path:
            path.add(u)
            u = succ[u]
        assert u==0 and len(path)==15
        F.append([-arc[uv] for uv in steps])
    for i in range(q):
        for j in range(q,15):
            forbid((i,nxt[j]),(j,nxt[i]))
    for M in (H,list(zip(*H))):
        for row in M:
            cap(list(row),2)
            for j in range(len(row)):
                F.append([-row[j],-row[(j+1)%len(row)]])
    for i,k in combinations(range(q),2):
        for j,l in combinations(range(p),2):
            for h3 in combinations((H[i][j],H[i][l],H[k][j],H[k][l]),3):
                F.append([-z for z in h3])
            for s,t in ((q+j,q+l),(q+l,q+j)):
                forbid((i,nxt[s]),(k,nxt[t]),(t,nxt[i]),(s,nxt[k]))
    score2 = 2*max(high(x,q) for x in X)
    low = (q*p-holes(q)-score2+1)//2
    cap(sum(H,[]),holes(q))
    for M in (P,N):
        cap([-u for row in M for u in row],q*p-low)
        for row in M:
            cap(row,9)
    with Glucose4(bootstrap_with=F,with_proof=True) as sat:
        ans = sat.solve()
        if ans:
            model = set(sat.get_model())
            print("two-cycle relaxation SAT",q,p,"minimum each direction",low,
                  [''.join('>' if a in model else '<' if b in model else '.'
                           for a,b in zip(pr,nr)) for pr,nr in zip(P,N)],flush=True)
        else:
            count,digest = replay(F,sat.get_proof())
            print("all-profile two-cycle checked UNSAT:",(q,p),
                  "doubled score bound",score2,"minimum each direction",low,
                  "CNF clauses",len(F),"RUP steps",count,"hash",digest,flush=True)
```
