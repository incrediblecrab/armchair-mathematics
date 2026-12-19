```python
from pathlib import Path
from tempfile import mkdtemp
from math import comb
from shutil import which
from threading import Timer
from itertools import product, combinations
import hashlib, json, time, zlib, base64
import numpy as np
from pysat.solvers import Glucose4

work = Path(mkdtemp(prefix="iu17-", dir=".")).resolve()
print("artifacts", work, flush=True)
print("tools", {s: which(s) for s in ("roundingsat", "veripb", "drat-trim", "gratgen", "cadical", "g++")}, flush=True)
n, target = 17, 17299
full = (1 << n) - 1
def K(m):
    r = m - m % 2
    return (1 << (m-r)) * sum(comb(r,j) for j in range(r//2+1, r+1))
splits = {m: K(m)*K(n-m) for m in range(2, n-1)}
P = max(splits.values())
assert P+1 == target
print("product sizes for splits 2..15", list(splits.values()))

def pid(a):
    return 9*((a>>2)&8191) + 3*(a&3).bit_count() + (a>>15).bit_count()
def representative(i):
    m, l, r = i//9, i%9//3, i%3
    return (m<<2) | ((1<<l)-1) | (((1<<r)-1)<<15)

N = 9*8192
rep = list(map(representative, range(N)))
assert all(pid(a)==i for i,a in enumerate(rep))
w = [comb(2,i%9//3)*comb(2,i%3) for i in range(N)]
assert sum(w)==1<<17
cuts = (0,*range(2,16),17)
prefix = [(1<<k)-1 for k in cuts]
up, down, U, D, F = (np.zeros(N,dtype=np.int32) for _ in range(5))
nv = 0
def new():
    global nv
    nv += 1
    return nv
for i,a in enumerate(rep):
    c = full^a
    b = c | (a & -a)
    e = c ^ (1<<(c.bit_length()-1)) if c else c
    up[i], down[i] = pid(b), pid(e)
    # In the orbit quotient, up/left reachability is dominance at
    # every block-end prefix; down/left uses the reversed suffix test.
    if any((a&h).bit_count() > (b&h).bit_count() for h in prefix):
        U[i] = new()
    if any((a>>k).bit_count() < (e>>k).bit_count() for k in cuts):
        D[i] = new()
    if U[i] and D[i]:
        F[i] = new()

knownU = [(a&255).bit_count()>=5 for a in rep]
knownD = [(a>>9).bit_count()<=3 for a in rep]
assert all(not knownU[i] or U[i] for i in range(N))
assert all(not knownD[i] or D[i] for i in range(N))
known_size = sum(w[i] for i in range(N) if knownU[i] and knownD[i])
assert known_size == P
live = np.flatnonzero(F).tolist()
print("live U,D,F; possible intersection mass; benchmark",
      np.count_nonzero(U), np.count_nonzero(D), len(live), sum(w[i] for i in live), known_size, flush=True)
np.savez_compressed(work/"profiles.npz", U=U,D=D,F=F,up=up,down=down,w=w,rep=rep)
solver = Glucose4(with_proof=True)
body = open(work/"clauses.body","w",buffering=1<<20)
opb = open(work/"decision.opb","w",buffering=1<<20)
nc = 0
def emit(c, pb=True):
    global nc
    c = tuple(map(int,c))
    solver.add_clause(c)
    body.write(" ".join(map(str,c))+" 0\n")
    if pb:
        opb.write(" ".join("+1 "+("x" if x>0 else "~x")+str(abs(x)) for x in c)+" >= 1 ;\n")
    nc += 1

for i,a in enumerate(rep):
    u,d,f = map(int,(U[i],D[i],F[i]))
    if not (u or d): continue
    # Together with left shifts, adding only at the right boundary
    # generates every addition; deleting at the left generates every deletion.
    if u and i%3<2:
        assert U[i+1]
        emit((-u,U[i+1]))
    if d and i%9//3:
        assert D[i-3]
        emit((-d,D[i-3]))
    swaps = (a>>1)&~a
    while swaps:
        bit = swaps & -swaps
        swaps -= bit
        j = pid(a ^ (3*bit))
        if i==j: continue
        if u:
            assert U[j]
            emit((-u,U[j]))
        if d:
            assert D[j]
            emit((-d,D[j]))
    if u and U[up[i]]:
        emit((-u,-U[up[i]]))
    if d and D[down[i]]:
        emit((-d,-D[down[i]]))
    if f:
        emit((-f,u))
        emit((-f,d))
        emit((f,-u,-d))

opb.write(" ".join(f"+{w[i]} x{F[i]}" for i in live)+f" >= {target} ;\n")
opb.close()
print("PB Boolean variables, clauses, objective terms", nv,nc,len(live),flush=True)

# Exact weighted threshold CNF: carry-save full adders, then a binary comparison.
cols = [[] for _ in range(19)]
for i in live:
    cols[w[i].bit_length()-1].append(int(F[i]))
out = []
for k,col in enumerate(cols[:-1]):
    while len(col)>=2:
        xs = [col.pop() for _ in range(min(3,len(col)))]
        s,t = new(),new()
        for vals in product((0,1), repeat=len(xs)):
            emit([(-x if v else x) for x,v in zip(xs,vals)]+[s if sum(vals)%2 else -s],False)
        if len(xs)==2:
            x,y = xs
            for c in ((-x,-y,t),(x,-t),(y,-t)): emit(c,False)
        else:
            for x,y in combinations(xs,2):
                emit((-x,-y,t),False)
                emit((x,y,-t),False)
        col.append(s)
        cols[k+1].append(t)
    out.append(col[0] if col else 0)
assert not cols[-1]
for j in range(len(out)):
    if target>>j&1:
        emit(([out[j]] if out[j] else [])+
             [out[k] for k in range(j+1,len(out)) if out[k] and not(target>>k&1)],False)
body.close()
import shutil
with open(work/"decision.cnf","wb") as dest, open(work/"clauses.body","rb") as src:
    dest.write(f"p cnf {nv} {nc}\n".encode())
    shutil.copyfileobj(src,dest)
(work/"clauses.body").unlink()
print("CNF variables, clauses",nv,nc,flush=True)
phases = []
for i in range(N):
    for x,val in ((U[i],knownU[i]),(D[i],knownD[i]),(F[i],knownU[i] and knownD[i])):
        if x: phases.append(int(x) if val else -int(x))
solver.set_phases(phases)
timer = Timer(105,solver.interrupt)
timer.start()
try:
    result = solver.solve_limited(expect_interrupt=True)
finally:
    timer.cancel()
    timer.join()
print("decision",result,"solver statistics",solver.accum_stats(),flush=True)
if result is False:
    proof = solver.get_proof()
    with open(work/"decision.drat","w") as dst:
        dst.writelines(line+"\n" for line in proof)
    print("UNSAT proof retained; not yet checked",len(proof),flush=True)
elif result is True:
    pos = set(x for x in solver.get_model() if x>0)
    kept = {i for i in live if int(U[i]) in pos and int(D[i]) in pos}
    fam = [a for a in range(full+1) if pid(a) in kept]
    def min_common(family):
        # dist[S] = min_{B in family} |B \ S|.
        dist = np.full(full+1,18,dtype=np.int16)
        dist[family] = 0
        for j in range(n):
            lo,hi = np.moveaxis(dist.reshape(-1,2,1<<j),1,0)
            np.minimum(hi,lo,out=hi)
        for j in range(n):
            lo,hi = np.moveaxis(dist.reshape(-1,2,1<<j),1,0)
            np.minimum(lo,hi+1,out=lo)
        return int(dist[full^np.asarray(family)].min())
    mi,ma = min_common(fam), n-min_common([full^a for a in fam])
    assert len(fam)>=target and mi>=2 and ma<=15
    packed = np.packbits(np.array([i in kept for i in range(N)],dtype=np.uint8),bitorder="little").tobytes()
    print("size, minimum intersection, maximum union",len(fam),mi,ma)
    print("profile bitset (little bit order), zlib then base85",base64.b85encode(zlib.compress(packed,9)).decode())
else:
    print("Interrupted: no exclusion.",flush=True)
solver.delete()
```
