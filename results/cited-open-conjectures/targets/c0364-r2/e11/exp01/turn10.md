```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
V = [(i,j) for i in range(9) for j in range(i,9)]
ix = {v:k for k,v in enumerate(V)}
op = defaultdict(list)
def edge(a,b):
    return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        op[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if i<j:
            tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in op.items() if len(ws)==2)
eid = {e:i for i,e in enumerate(E)}
R = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        R[k,ix[v]] += z

# Unmatched class, fixed physical orientation. q is the total number of twos.
e = np.eye(26,dtype=int)
zero = 0*e[0]
d = list(e[:8])
g = list(e[8:15])
x = [zero]+list(e[15:21])+[zero]
q = sum(x,zero)
y = [zero,zero]+list(e[21:26])+[q-sum(e[21:26],zero)]
p = sum(d,zero)-3*q
lam = [sum(g[i:],zero) for i in range(8)]
mu = [p+q,q,q]+[zero]*5
nu = [a+b for a,b in zip(lam,d)]
rows = [(a-b-c,b,c) for a,b,c in zip(d,x,y)]
H = np.array([sum((lam[t]+sum(rows[t][:i],zero) for t in range(j)),zero)
              for i,j in V])
S = R@H
# Free displacement coordinates are five independent twos and five threes.
# The sixth two count changes by minus the sum of the first five.
D = np.zeros((26,10),dtype=int)
D[15:20,:5] = np.eye(5,dtype=int)
D[20,:5] = -1
D[21:,5:] = np.eye(5,dtype=int)
assert not np.any(np.array(lam+mu+nu)@D)

allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word)
    i=8-L
    res=[]
    def walk(s,left,dn,top,m):
        j=i+s
        a,b,c=(i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in allowed:
            if bot!=word[s] or dl!=dn:
                continue
            mm=m
            for z,u,v in ((bot,a,b),(r,b,c),(dn,a,c)):
                if z==2:
                    if edge(u,v) not in eid:
                        break
                    mm|=1<<eid[edge(u,v)]
            else:
                if s==L-1:
                    if r<2:
                        res.append((top,r,left,mm))
                else:
                    for nxt,t,rr in allowed:
                        if rr==r:
                            walk(s+1,left,nxt,top+(t,),mm)
    for dn in (0,1):
        walk(0,dn,dn,(),0)
    return res
@cache
def puzzles(word):
    if not word:
        return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|ss)
            for top,r,d,m in strips(word) for J,K,ss in puzzles(top)]
B=np.zeros((3,256,45),dtype=int)
for h,path in enumerate(([(0,i) for i in range(9)],[(i,8) for i in range(9)],
                         [(i,i) for i in range(9)])):
    for m in range(1,256):
        b=m&-m
        t=b.bit_length()-1
        B[h,m]=B[h,m^b]
        B[h,m,ix[path[t+1]]]+=1
        B[h,m,ix[path[t]]]-=1

def tup(a):
    return tuple(map(int,a))
U = sorted(set(map(tup,S))-{tup(zero)})
uid = {w:i for i,w in enumerate(U)}
F,mask,tally = {},{},0
for I in range(1,255):
    sols=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        sols[J,K].append(s)
    for (J,K),ss in sols.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            ids=[j for j in range(84) if s>>j&1]
            assert np.array_equal(R[ids].sum(axis=0),lhs)
            tally+=1
        if len(ss)==1:
            h=(I,J,K)
            F[h]=tup(lhs@H)
            mask[h]=tuple(sorted(uid[tup(S[j])] for j in ids if np.any(S[j])))
assert tally==9011 and len(F)==8499
G=defaultdict(list)
def cg(m,t):
    return 8*(m&((1<<t)-1)).bit_count()-t*m.bit_count()
for h in F:
    I,J,K=h
    v=tuple(cg(I,t) for t in range(1,8))+tuple(cg(J,t) for t in (1,3))+tuple(-cg(K,t) for t in range(1,8))
    G[v].append(h)
small=[]
A=np.empty((len(G),16),dtype=int)
for v in sorted(G,key=lambda v:(sum(v),v)):
    if small and np.any(np.all(A[:len(small)]<=v,axis=1)):
        continue
    A[len(small)]=v
    small.append(min(G[v],key=lambda h:(h[0].bit_count(),h)))
assert len(small)==1161

# Strict support certificate. W is integral with positive slack at every
# nonidentically-zero restricted rhombus. For any strict boundary B,
# NB-W is Horn-feasible for large N, hence admits a hive. This gives
# a rational point with all these slacks positive in the fiber at B.
WX=[0,10,10,10,10,10,10,0]
WY=[0,0,1,1,1,1,1,55]
W1=[100]+[5]*7
W=np.array([a+b+c for a,b,c in zip(WX,WY,W1)]+[150]*7+WX[1:7]+WY[2:7])
assert min(np.array(U)@W)>0 and p@W>0 and q@W>0
assert all(hv@W>0 for hv in g+[nu[i]-nu[i+1] for i in range(7)])
N=np.array(U)@D
# Every positive dependence of fiber normals thus gives an OR of positive
# slacks at the integral anchor. Enumerate short dependencies, verifying
# each over Z. Missing dependencies only weaken this necessary condition.
def minimize(sets):
    keep=[]
    for a in sorted(set(sets),key=lambda a:(len(a),tuple(sorted(a)))):
        if not any(b<=a for b in keep):
            keep.append(a)
    return keep
possets = {frozenset(m) for m in mask.values()}
assert frozenset() not in possets
orig=len(possets)
encoded=[sum(int(v)*128**j for j,v in enumerate(row)) for row in N]
half=defaultdict(list)
for k in range(1,4):
    for c in combinations_with_replacement(range(len(U)),k):
        half[sum(encoded[i] for i in c)].append(c)
for code,cs in half.items():
    if code<0 or -code not in half:
        continue
    for a in cs:
        for b in half[-code]:
            support=frozenset(a+b)
            if support in possets:
                continue
            assert not np.any(N[list(a+b)].sum(axis=0))
            possets.add(support)
for a in half.get(0,()):
    assert not np.any(N[list(a)].sum(axis=0))
    possets.add(frozenset(a))
possets=minimize(possets)

# SAT variables encode lower thresholds, never upper truncations on the
# integer slacks themselves. Lex order uses the ten free coordinates.
solver=Solver(name="g4")
last=0
def var():
    global last
    last+=1
    return last
lit={}
def threshold(i,k):
    if (i,k) not in lit:
        v=var()
        lit[i,k]=v
        if k>1:
            solver.add_clause([-v,threshold(i,k-1)])
    return lit[i,k]
for c in possets:
    solver.add_clause([threshold(i,1) for i in c])
def pred(move):
    delta=N@np.asarray(move)
    return tuple(threshold(i,-int(z)) for i,z in enumerate(delta) if z<0)

# First small displacements, then all {-1,0,1} six-entry redistributions
# in each letter. Three distinct moves with the same requirements already
# force a fourth hive, regardless of which defect positions they reach.
ar=[a for a in product((-1,0,1),repeat=6) if sum(a)==0]
dirs=set()
initial=set()
for a,b in product(ar,repeat=2):
    if not any(a+b):
        continue
    m=a[:5]+b[:5]
    dirs.add(m)
    if sum(map(abs,a))<=2 and sum(map(abs,b))<=2:
        initial.add(m)
        if not any(a) or not any(b):
            initial.add(tuple(2*v for v in m))
dirs.update(initial)
usedmoves=set()
seenpos=Counter()
last1=last2=None
def addmoves(C):
    global last1,last2
    for m in sorted(C-usedmoves):
        usedmoves.add(m)
        req=pred(m)
        if next(v for v in m if v)<0:
            solver.add_clause([-z for z in req])
            continue
        if seenpos[req]>=3:
            continue
        seenpos[req]+=1
        if seenpos[req]==3:
            solver.add_clause([-z for z in req])
            continue
        # Forward sequential counter. If >=3 moves work, propagation fails.
        u=var()
        solver.add_clause([-z for z in req]+[u])
        a,b=var(),var()
        solver.add_clause([-u,a])
        if last1 is not None:
            solver.add_clause([-last1,a])
            solver.add_clause([-u,-last1,b])
            solver.add_clause([-last2,b])
            solver.add_clause([-u,-last2])
        last1,last2=a,b
addmoves(initial)
print("Reverified identities",tally,"distinct nonzero restricted slacks",len(U),
      "puzzle positivity supports",orig,"minimal supports after circuit cuts",len(possets),
      "strict support witness minimum slack",int(min(np.array(U)@W)),flush=True)

# When the relaxation is UNSAT, the true >=3 minus >=4 boundary projection
# is exactly empty. A SAT relaxation is not an existence result.
def solve(assumptions=(),budget=8000):
    solver.conf_budget(budget)
    return solver.solve_limited(assumptions=list(assumptions))
global_ans=solve()
print("Global relaxation, small moves:",global_ans,"elapsed",round(monotonic()-start,2),flush=True)
if global_ans is not False:
    addmoves(dirs)
    global_ans=solve(budget=20000)
    print("Global relaxation, extended moves:",global_ans,"elapsed",round(monotonic()-start,2),flush=True)

# Add a single target physical margin exactly: nonnegative integer terms
# sum to one iff one singleton term is positive (not >=2) and all others
# are zero. Duplicate restricted slack forms retain their multiplicities.
selectors={}
def selector(h):
    if h in selectors:
        return selectors[h]
    a=var()
    elems=Counter(mask[h])
    good=[]
    for i,mult in elems.items():
        if mult>1:
            solver.add_clause([-a,-threshold(i,1)])
        else:
            good.append(threshold(i,1))
            solver.add_clause([-a,-threshold(i,2)])
    solver.add_clause([-a]+good)
    for x,y in combinations(good,2):
        solver.add_clause([-a,-x,-y])
    selectors[h]=a
    return a
stats=Counter()
residual=[]
if global_ans is False:
    stats["exact empty"]=len(small)
else:
    for h in sorted(small,key=lambda h:(h[0].bit_count(),h)):
        if monotonic()-start>246:
            break
        ans=solve([selector(h)],budget=2800)
        if ans is False:
            stats["exact empty"]+=1
        else:
            stats["relaxed SAT" if ans else "unknown"]+=1
            residual.append(h)
print("Unmatched, all p,q and all partition gaps: margin-one projections",dict(stats),
      "not attempted",len(small)-sum(stats.values()),flush=True)
print("Residual masks",residual if len(residual)<=80 else (len(residual),residual[:35]),
      "directions",len(usedmoves),"elapsed",round(monotonic()-start,2))
solver.delete()
```
