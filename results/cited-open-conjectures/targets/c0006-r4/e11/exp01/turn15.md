```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
import gzip
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

# Graph 5 has zero slack. At a blue cell let a be the incoming row
# counter (from the right), b the incoming column counter (from above).
# The outgoing counters are max(a,b), max(b,a+1). Total gain >=1.
# There are exactly 318 blue cells and at most 318 units of total gain.
# Thus every gain is one, forcing the outgoing pair to be (b,a+1).
# This encodes the resulting equalities in both directions.
w = [1,2,3,4,5,6,6,6]
A = [134,73,49,50,76,140,146,97]
n = sum(w)
T = range(len(w))
cc = [min(6,i,n-i) for i in range(n)]
rc = [min(6,i,n-1-i) for i in range(n)]
assert sum(cc)+sum(rc)==318
assert sum(w[t]*w[u] for t,u in combinations(T,2) if A[t]>>u&1)==210

W = np.array(w,dtype=np.int16)
M = np.array([[a>>t&1 for t in T] for a in A],dtype=np.int16)
rad = W.astype(np.int64)+1
step = np.cumprod([1,*rad[:-1]])
ix = np.arange(rad.prod(),dtype=np.int32)
L = ((ix[:,None]//step)%rad).astype(np.int16)
R = W-L
k = L.sum(axis=1)
eL = ((L@M)*L).sum(axis=1)//2
eR = ((R@M)*R).sum(axis=1)//2
ok = ((k*(k-1)//2-eL >= np.r_[0,np.cumsum(cc)][k]) &
      ((n-k)*(n-1-k)//2-eR >= np.r_[np.cumsum(rc[::-1])[::-1],0][k]))
for m in range(1,256):
    ids = np.flatnonzero(ok & (k>=7) & (k<=26))
    I = [t for t in T if m>>t&1]
    U = L[ids][:,I]
    a = U.sum(axis=1)
    excess = U@(1-M[I,:])-6
    ok[ids[(a>=7) & ((np.maximum(excess,0)*R[ids]).sum(axis=1)>6*(a-6))]] = False

before = L@(1-M)
after = R@(1-M)-1
usable = (R>0) & (before>=np.array(cc+[0])[k,None]) & (after>=np.array(rc+[0])[k,None])
fw = np.zeros(len(ix),dtype=bool)
bw = fw.copy()
fw[0] = bw[-1] = True
for h in range(n):
    ids = np.flatnonzero(ok & fw & (k==h))
    for t in T:
        s = ids[usable[ids,t]]
        fw[s+step[t]] = True
for h in reversed(range(n)):
    ids = np.flatnonzero(ok & (k==h))
    for t in T:
        s = ids[usable[ids,t]]
        bw[s] |= bw[s+step[t]]
live = fw & bw & ok
assert int(live.sum())==3850

P = IDPool()
one = P.id()
C = [[one]]
def add(*xs):
    if one in xs: return
    c = list(dict.fromkeys(x for x in xs if x!=-one))
    if not any(-x in c for x in c): C.append(c)
def exactly(xs):
    C.append(xs[:])
    C.extend(CardEnc.atmost(xs,bound=1,vpool=P,encoding=EncType.seqcounter).clauses)
X = [[P.id() for t in T] for i in range(n)]
for row in X: exactly(row)
state = {int(s):P.id() for s in ix[live]}
for h in range(n+1):
    exactly([state[int(s)] for s in ix[live & (k==h)]])
for h in range(n):
    inc = {}
    supports = [[] for _ in T]
    for s0 in ix[live & (k==h)]:
        s = int(s0)
        arcs = []
        for t in T:
            d = s+int(step[t])
            if not usable[s,t] or d not in state:
                add(-state[s],-X[h][t])
                continue
            v = P.id()
            add(-v,state[s])
            add(-v,state[d])
            add(-v,X[h][t])
            add(-state[s],-X[h][t],v)
            arcs.append(v)
            supports[t].append(v)
            inc.setdefault(d,[]).append(v)
        add(-state[s],*arcs)
    for d,arcs in inc.items(): add(-state[d],*arcs)
    for t in T: add(-X[h][t],*supports[t])

def level(axis,v,boundary,d):
    if axis=="r":
        lo = max(0,rc[v]-(boundary-v-1))
        hi = min(rc[v],n-boundary)
    else:
        lo = max(0,cc[v]-(v-boundary))
        hi = min(cc[v],boundary)
    if d<=lo: return one
    if d>hi: return -one
    return P.id((axis,v,boundary,d))

def eqif(guard,x,y):
    add(-guard,-x,y)
    add(-guard,x,-y)

for i,j in combinations(range(n),2):
    b = P.id()
    for u,v in ((i,j),(j,i)):
        for t in T:
            add(-X[u][t],b,*(X[v][s] for s in T if A[t]>>s&1))
            add(-X[u][t],-b,*(X[v][s] for s in T if not A[t]>>s&1))
    for d in range(1,8):
        a = level("r",i,j+1,d)
        ao = level("r",i,j,d)
        c = level("c",j,i,d)
        co = level("c",j,i+1,d)
        add(-a,ao)
        add(-c,co)
        add(-ao,level("r",i,j,d-1))
        add(-co,level("c",j,i+1,d-1))
        eqif(-b,a,ao)
        eqif(-b,c,co)
        eqif(b,ao,c)
        eqif(b,co,level("r",i,j+1,d-1))
base = len(C)

# A complete blue U x V supplies independent lower bounds for the same
# counters. Prefix and suffix counts below are exact for the chosen word.
BM = [255^row for row in A]
bic = []
for m in range(1,256):
    v = 255
    for t in T:
        if m>>t&1: v &= BM[t]
    if not v: continue
    u = 255
    for t in T:
        if v>>t&1: u &= BM[t]
    if m==u and min(sum(w[t] for t in T if mask>>t&1) for mask in (u,v))>=4:
        bic.append((u,v))
masks = sorted(set(m for pair in bic for m in pair))
member = {}
for m in masks:
    for i in range(n):
        y = member[m,i] = P.id()
        for t in T: add(-X[i][t],y if m>>t&1 else -y)
def cnt(m,side,k,d):
    length = k if side==0 else n-k
    total = sum(w[t] for t in T if m>>t&1)
    if d<=max(0,total-(n-length)): return one
    if d>min(total,length): return -one
    return P.id(("count",m,side,k,d))
for m in masks:
    for i in range(n):
        y = member[m,i]
        for side in (0,1):
            old,new = (i,i+1) if side==0 else (i+1,i)
            for d in range(1,8):
                a,h,f = cnt(m,side,old,d),cnt(m,side,old,d-1),cnt(m,side,new,d)
                add(-a,f)
                add(-h,-y,f)
                add(-f,a,h)
                add(-f,a,y)
for u,v in bic:
    for i,j in combinations(range(n),2):
        for d in range(1,8):
            add(-member[u,i],-cnt(u,0,i,d),-cnt(v,1,j,d),level("r",i,j,d))
            add(-member[v,j],-cnt(u,0,i+1,d),-cnt(v,1,j+1,d-1),level("c",j,i+1,d))

out = Path(mkdtemp(prefix="mc3-ap14-zero-slack-"))
print("directory",out,"states",len(state),"bicliques",len(bic),"clauses",base,len(C),flush=True)
for stage,clauses,budget in (("wire",C[:base],130000),("biclique",C,550000)):
    tick = monotonic()
    with Glucose4(bootstrap_with=clauses,with_proof=True) as S:
        S.conf_budget(budget)
        ans = S.solve_limited()
        print(stage,"status",ans,"conflicts",S.accum_stats()["conflicts"],
              "seconds",round(monotonic()-tick,2),flush=True)
        if ans is None: continue
        if ans:
            model = set(S.get_model())
            word = [next(t for t,x in enumerate(row) if x in model) for row in X]
            pairs = list(combinations(range(n),2))
            red = {e for e in pairs if A[word[e[0]]]>>word[e[1]]&1}
            blue = set(pairs)-red
            tri = sum(all(e in red for e in combinations(q,2)) for q in combinations(range(n),3))
            f = dict.fromkeys(blue,1)
            for r in range(2,14):
                if r%2: f = {(i,j):sum(f.get((i,b),0) for b in range(j+1,n)) for i,j in blue}
                else: f = {(i,j):sum(f.get((a,j),0) for a in range(i)) for i,j in blue}
            print("order",word,"red mask",hex(sum(int(e in red)<<h for h,e in enumerate(pairs))),
                  "triangles/AP14",tri,sum(f.values()),flush=True)
            assert tri==sum(f.values())==0
            break
        trace = S.get_proof()
    nv = max(abs(x) for cl in clauses for x in cl)
    cnf = (f"p cnf {nv} {len(clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
    proof = ("\n".join(trace)+"\n").encode()
    for ext,data in (("cnf",cnf),("drup",proof)):
        (out/f"g5-{stage}.{ext}.gz").write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
        print(ext,nv,len(clauses),"bytes",len(data),"sha256",sha256(data).hexdigest(),flush=True)
    del cnf,proof
    tick = monotonic()
    added = 0
    with Minisat22(bootstrap_with=clauses) as V:
        empty = False
        for line in trace:
            if line.startswith("d"): continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            ok,_ = V.propagate(assumptions=[-x for x in c])
            assert not ok,(added,line)
            added += 1
            if not c:
                empty = True
                break
            V.add_clause(c)
        assert empty
    print("graph 5 independently verified RUP additions",added,"seconds",round(monotonic()-tick,2),flush=True)
    break
```
