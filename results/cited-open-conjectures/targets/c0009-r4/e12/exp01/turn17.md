```python
from itertools import combinations, permutations
from functools import lru_cache
from time import monotonic
from collections import Counter
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# The nine unresolved NONWRAPPING 29-gap cases all have the same physical
# order: nine exterior vertices, A, a merge of X and Y, B. Z is the
# one exterior vertex missing A. Both flanks have degree 24, every
# other vertex degree 25. Solve the red problem directly on the unknown
# merge, not by accepting projected models and adding individual copies.
start=monotonic()
E=list(range(9)); A=9; X=list(range(10,25)); Y=list(range(25,39)); B=39
J=X+Y; vertices=list(range(40)); pairs=list(combinations(vertices,2))
pool=IDPool(); f=[]
def v(*key): return pool.id(key)
def x(i,j): return v("blue",min(i,j),max(i,j))
def neg(q): return not q if type(q) is bool else -q
def emit(*cl):
    if not any(t is True for t in cl):
        f.append([t for t in cl if t is not False])
def card(ls,k,low=False):
    ls=list(ls)
    if low and k<=0 or not low and k>=len(ls): return
    if low and k>len(ls) or not low and k<0: f.append([]); return
    if low and k==len(ls) or not low and k==0:
        f.extend([[t if low else -t] for t in ls]); return
    op=CardEnc.atleast if low else CardEnc.atmost
    f.extend(op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter).clauses)
def exact(ls,k):
    ls=list(ls); card(ls,k); card(ls,k,True)
def anyof(key,ls):
    ls=list(ls); t=v(*key)
    f.append([-t]+ls)
    f.extend([[-j,t] for j in ls])
    return t

def before(i,j):
    if i in X and j in Y: return v("X before Y",i,j)
    if i in Y and j in X: return -v("X before Y",j,i)
    return i<j
for h,i in enumerate(X):
    for k,j in enumerate(Y):
        t=before(i,j)
        if h: emit(-t,before(X[h-1],j))
        if k+1<len(Y): emit(-t,before(i,Y[k+1]))
        emit(-t,-x(i,j))

exc={i:v("exception",i) for i in E}; exact(exc.values(),1)
emit(x(A,B))
for i in X: emit(x(A,i)); emit(-x(B,i))
for i in Y: emit(-x(A,i)); emit(x(B,i))
for i in E:
    emit(x(B,i)); emit(x(A,i),exc[i]); emit(-x(A,i),-exc[i])
for i in E+J: exact([-x(i,j) for j in vertices if i!=j],14)

# There are exactly three holes per schedule. A alone needs all three
# on its left in the column-first schedule. Thus for exterior vertex j
# all min(4,j) earlier-column slots must fill. In the row-first schedule
# A also needs three holes and the last five physical vertices form a
# red K5. In particular the last four gap seats are X.
for j in E:
    card([-x(i,j) for i in E if i<j],min(4,j),True)
for i in X[-4:]:
    for j in Y: emit(neg(before(i,j)))
for i,j in combinations(X[-4:]+[B],2): emit(-x(i,j))

# If e<f are common exterior vertices joined in blue, x_i -> x_j
# inside J with i in X prevents j from seeing e (cycle e,f,A,i,j).
# Dually a blue i -> j with j in Y prevents i from seeing f. Take
# the UNION over all sources/sinks, not a separate clique per anchor.
ce={}
for i,j in combinations(E,2):
    t=v("common edge",i,j); ce[i,j]=t
    emit(-t,-exc[i]); emit(-t,-exc[j]); emit(-t,x(i,j))
    emit(t,exc[i],exc[j],-x(i,j))
f.append(list(ce.values()))
src={i:anyof(("source",i),[t for (a,b),t in ce.items() if a==i]) for i in E}
snk={i:anyof(("sink",i),[t for (a,b),t in ce.items() if b==i]) for i in E}
for i in E: emit(-src[i],-snk[i])
seen={}
for key,flags in (("src",src),("snk",snk)):
    for i in J:
        sub=[]
        for e in E:
            t=v("contact",key,e,i); sub.append(t)
            emit(-t,flags[e]); emit(-t,x(i,e)); emit(t,-flags[e],-x(i,e))
        seen[key,i]=anyof(("sees",key,i),sub)
for i,j in permutations(J,2):
    if i in X: emit(neg(before(i,j)),-seen["src",j],-x(i,j))
    if j in Y: emit(neg(before(i,j)),-seen["snk",i],-x(i,j))
card([seen["src",i] for i in X],8)
card([seen["snk",j] for j in Y],8)

# Precompute possible physical triples i<k<j. Even though a merge is
# unknown, all comparisons outside the X,Y pair of chains are constants.
triples=[]
for ss in combinations(vertices,3):
    for i,k,j in permutations(ss):
        a,b=before(i,k),before(k,j)
        if a is False or b is False: continue
        guard=[neg(t) for t in (a,b) if t is not True]
        triples.append((i,k,j,guard))
        f.append(guard+[-x(i,k),-x(k,j),v("blue two",i,j)])
        f.append(guard+[-v("blue two",i,k),-v("blue two",k,j),-x(i,j)])

# Exact red interval ranks. A path starting i,j continues j,k for
# some k strictly between i and j. A shared elbow literal records
# "outer edge red and the middle vertex is physically between".
# For each orientation, forbid a ninth edge, retaining every merge.
state={(i,j,h):v("red path",i,j,h) for i,j in permutations(vertices,2)
       for h in range(2,9)}
for i,k,j,guard in triples:
    t=v("usable outer",i,k,j)
    f.append(guard+[x(i,j),t])
    for a,b in ((i,j),(j,i)):
        f.append([-t,x(b,k),state[a,b,2]])
        for h in range(2,8):
            f.append([-t,-state[b,k,h],state[a,b,h+1]])
        f.append([-t,-state[b,k,8]])

# The flank neighborhood rank inequalities are inexpensive on these
# fixed chains. Omit Z from the A levels by conditioning on the edge.
for z,w,order in ((A,B,X+[B]+E),(B,A,Y[::-1]+[A]+E[::-1])):
    rk={i:[v("rank",z,i,r) for r in range(3)] for i in order}
    for i,ls in rk.items():
        f.append([-x(z,i)]+ls)
        for t in ls: emit(-t,x(z,i))
        for t,u in combinations(ls,2): emit(-t,-u)
        if i in E: emit(exc[i],-ls[0])
    emit(rk[w][0])
    for r in range(3): card([rk[i][r] for i in order],9)
    for i,j in combinations(order,2):
        for r in range(3):
            for s in range(r+1): emit(-rk[i][r],-rk[j][s],-x(i,j))

# Independently verify the structural implication about the last four:
# near the right boundary, in the row-first schedule a row at distance
# d=1..4 from the end occurs exactly d times, with just d possible
# red neighbors. None of the holes is available to such a row.
for pos in range(35,39):
    l,r=0,39; need=0
    for h in range(8):
        if h%2==0: need+=l<=pos<r; r-=1
        else: l+=1
    assert need==39-pos

def verify(model):
    yes={t for t in model if t>0}
    def holds(t): return t if type(t) is bool else (abs(t) in yes)==(t>0)
    order=sorted(vertices,key=lambda j:sum(holds(before(i,j)) for i in vertices if i!=j))
    assert all(holds(before(i,j)) for i,j in combinations(order,2))
    rows=[sum(1<<j for j in vertices if i!=j and x(order[i],order[j]) in yes)
          for i in vertices]
    def blue(i,j): return (rows[i]>>j)&1
    @lru_cache(None)
    def paths(i,j,h,r):
        if j-i<h or blue(i,j): return 0
        if h==1: return 1
        return sum(paths(i,k,h-1,0) if r else paths(k,j,h-1,1) for k in range(i+1,j))
    I,R=[sum(paths(i,j,9,r) for i,j in pairs) for r in (0,1)]
    C=sum(all(blue(q[h-1],q[h]) for h in range(5)) for q in combinations(vertices,5))
    print("physical blue rows",rows,"independent (I,R,C)",(I,R,C),flush=True)
    assert (I,R,C)==(0,0,0)
    raise SystemExit

print("variable-order triples, variables, clauses",len(triples),pool.top,len(f),flush=True)
pending=set(E)
with Solver(name="g4",bootstrap_with=f) as s:
    for budget in (350,1400,6000,22000,80000):
        for e in sorted(pending):
            if monotonic()-start>245: break
            s.conf_budget(budget)
            ans=s.solve_limited(assumptions=[exc[e]])
            if ans is True: verify(s.get_model())
            if ans is False:
                pending.remove(e); s.add_clause([-exc[e]])
        print("budget",budget,"UNSAT",9-len(pending),"/ 9; remaining physical Z",
              sorted(pending),flush=True)
        if not pending or monotonic()-start>245: break
```
