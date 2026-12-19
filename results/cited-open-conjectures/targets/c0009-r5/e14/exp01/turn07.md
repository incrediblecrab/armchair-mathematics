```python
from itertools import combinations, chain
from functools import cache
from hashlib import sha256
from threading import Timer
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
n = 28
V = range(n)
edges = list(combinations(V, 2))
E = {p:j for j,p in enumerate(edges,1)}
L = list(combinations(range(7),2))
R = [(27-b,27-a) for a,b in L]
U, H = np.triu_indices(n,1)
upper = np.triu(np.ones((n,n),dtype=bool),1)
off = ~np.eye(n,dtype=bool)
one = off.astype(np.int64)
zero = np.zeros((n,1),dtype=np.int64)
rng = np.random.default_rng(470904)

# Count both orientations by directed nested edges. The sensitivity of
# a multilinear path count to one edge is prefix count times suffix count,
# summed over the eight possible positions of the edge.
def inward(M):
    s = np.concatenate((zero,M.cumsum(axis=1)),axis=1)
    z = np.where(upper, s[:,:-1].diagonal()[None,:]-s[:,1:].T,
                 s[:,:-1].T-s[:,1:].diagonal()[None,:])
    np.fill_diagonal(z,0)
    return z

def outward(M):
    s = np.concatenate((zero.T,M.cumsum(axis=0)),axis=0)
    z = np.where(upper,(s[-1,:]-s[1:,:]).T,s[:-1,:].T)
    np.fill_diagonal(z,0)
    return z

def score(B, grad=False):
    red = one-B
    tail = [one]
    for _ in range(7):
        tail.append(inward(red*tail[-1]))
    end = red*tail[-1]
    F = int(end[U,H].sum())
    G = int(end[H,U].sum())
    A = np.triu(B,1)
    A2 = A@A
    A3 = A2@A
    C = int((A3*A).sum())
    if not grad:
        return F,G,C
    pre = one
    D = tail[7].copy()
    for j in range(1,8):
        pre = outward(red*pre)
        D += pre*tail[7-j]
    P = (D+D.T)[U,H]
    Q = (A3+A@A2.T+A.T@A@A.T+A2.T@A)[U,H]
    sign = 2*B[U,H]-1
    return (F,G,C),sign*P,-sign*Q

def census(B):
    b = B.tolist()
    F = G = C = s9 = s4 = 0
    for a,h,c,d,e,f,g,j,k in combinations(V,9):
        s9 += 1
        if not b[a][k]:
            F += not (b[k][h] or b[h][j] or b[j][c] or b[c][g] or
                      b[g][d] or b[d][f] or b[f][e])
            G += not (b[a][j] or b[j][h] or b[h][g] or b[g][c] or
                      b[c][f] or b[f][d] or b[d][e])
    for a,h,c,d in combinations(V,4):
        s4 += 1
        C += b[a][h] and b[h][c] and b[c][d] and b[a][d]
    assert (s9,s4)==(6906900,20475)
    return F,G,C

W = np.zeros((27,27),dtype=np.int64)
def row(v,ns):
    for w in ns:
        W[v,w] = W[w,v] = 1
for v in (0,2): row(v,range(12,27))
row(1,[*range(7,20),24,26])
for v in (3,5,6): row(v,[*range(7,20),22,24,26])
row(4,[*range(12,25),26])
row(7,range(15,27))
row(8,[15,16,*range(18,27)])
row(9,[17,*range(19,27)])
row(10,range(18,27))
row(11,[15,*range(18,27)])
for v in range(12,15): row(v,range(20,27))
for v in range(15,20): row(v,[20,21,23,25])
assert W.sum()==398

seeds = []
for gap in range(8):
    for twin in range(27):
        labels = list(range(27))
        labels.insert(gap,twin)
        k = twin+(twin>=gap)
        b = W[np.ix_(labels,labels)]
        for col in (0,1):
            b[gap,k] = b[k,gap] = col
            seeds.append(b.copy())
labels = list(range(27))
labels.insert(7,7)
b = W[np.ix_(labels,labels)]
assert score(b)==(4,2,0)
v,dp,dc = score(b,True)
for j in rng.choice(len(edges),size=30,replace=False):
    x,y = edges[j]
    b[x,y] ^= 1
    b[y,x] ^= 1
    f,g,c = score(b)
    assert (f+g-v[0]-v[1],c-v[2])==(dp[j],dc[j])
    b[x,y] ^= 1
    b[y,x] ^= 1

# Exact branch SAT encoding; none of the phase suggestions are clauses.
base = []
nv = len(E)
def fresh():
    global nv
    nv += 1
    return nv
arc = {p:fresh() for p in edges if 1<p[1]-p[0]<27}
for a,b,c in combinations(V,3):
    for p,x,y,d in (((a,c),(a,b),(b,c),1),((a,b),(a,c),(b,c),-1),
                    ((b,c),(a,b),(a,c),-1)):
        if p in arc:
            base.append((-E[x],-E[y],d*arc[p]))

states = {}
@cache
def path(k,l,r,d):
    z = states[k,l,r,d] = fresh()
    if r-l+1>k:
        s = path(k,l+1,r,1) if d else path(k,l,r-1,0)
        base.append((-s,z))
    c = [E[l,r],z]
    if k>2:
        t = path(k-1,l,r-1,0) if d else path(k-1,l+1,r,1)
        c.append(-t)
    base.append(c)
    return z
for l,r in edges:
    if r-l>=8:
        base.extend(((E[l,r],-path(8,l+1,r,1)),(E[l,r],-path(8,l,r-1,0))))

def phases(B):
    def lit(x,t): return x if t else -x
    ph = [lit(e,B[a,b]) for (a,b),e in E.items()]
    for (a,b),z in arc.items():
        ph.append(lit(z,any(B[a,k] and B[k,b] for k in range(a+1,b))))
    @cache
    def val(k,l,r,d):
        if r-l+1<k: return False
        if k==1: return True
        if d:
            return val(k,l+1,r,1) or (not B[l,r] and val(k-1,l,r-1,0))
        return val(k,l,r-1,0) or (not B[l,r] and val(k-1,l+1,r,1))
    ph.extend(lit(x,val(*p)) for p,x in states.items())
    return ph

def rup(cs,pr):
    pr.seek(0)
    h = sha256()
    cnt = 0
    with Minisat22() as v:
        ok = True
        for c in cs:
            if ok: ok = v.add_clause(c,no_return=False)
        for line in chain(pr,(b"0",)):
            w = line.split()
            if not w or w[0]==b"d": continue
            assert w[-1]==b"0"
            c = list(map(int,w[:-1]))
            if ok and v.propagate(assumptions=[-x for x in c])[0]:
                return False,cnt,"non-RUP"
            cnt += 1
            h.update(b" ".join(w)+b"\n")
            if not c: return True,cnt,h.hexdigest()
            if ok: ok = v.add_clause(c,no_return=False)

def show(i,B):
    fs = next((j for j,p in enumerate(L) if B[p]),21)
    rs = next((j for j,p in enumerate(R) if B[p]),21)
    assert fs==i and rs>=i
    print("first-blue indices",fs,rs,"blue count",int(B.sum()//2),
          "larger blue neighbors:",[[b for b in range(a+1,n) if B[a,b]]
                                    for a in V],flush=True)
    s = census(B)
    assert s==score(B)
    print("independent census 6906900 nine-sets, 20475 four-sets:",s,flush=True)
    return s

record = None
checked = []
for i in range(17):
    fixed = {L[i]:1, **{p:0 for j in range(i) for p in (L[j],R[j])}}
    units = [E[p] if val else -E[p] for p,val in fixed.items()]
    free = np.array([p not in fixed for p in edges])
    shortlist = []
    for bb in seeds:
        B = bb.copy()
        for (x,y),c in fixed.items(): B[x,y] = B[y,x] = c
        s = score(B)
        shortlist.append((sum(s),B,s))
    shortlist.sort(key=lambda t:t[0])
    best,champ,counts = shortlist[0]
    champ = champ.copy()
    initial = counts
    it = 0
    until = min(monotonic()+5.0,start+255)
    while best and monotonic()<until:
        if it%100==0:
            B = (champ if it%300!=200 else shortlist[int(rng.integers(16))][1]).copy()
            tabu = np.zeros(len(edges),dtype=int)
            weight = float(rng.choice((0.2,0.5,1,2,5)))
        if it%25==0:
            weight = float(rng.choice((0.2,0.5,1,2,5)))
        s,dp,dc = score(B,True)
        delta = dp+weight*dc
        valid = free & ((tabu<=it) | (sum(s)+dp+dc<best))
        ids = np.flatnonzero(valid)
        j = int(ids[np.argmin(delta[ids]+rng.random(len(ids))*0.9)])
        x,y = edges[j]
        B[x,y] ^= 1
        B[y,x] ^= 1
        tabu[j] = it+int(rng.integers(5,15))
        total = int(sum(s)+dp[j]+dc[j])
        if total<best:
            counts = score(B)
            assert sum(counts)==total
            best,champ = total,B.copy()
        it += 1
    print("branch",i,L[i],"best insertion phases",initial,"after",it,
          "legal single-edge moves",counts,flush=True)
    if record is None or best<record[0]:
        record = best,i,champ.copy()
    if best==0:
        assert show(i,champ)==(0,0,0)
        break
    cnf = [[x] for x in units]+base
    with Glucose4(bootstrap_with=cnf,with_proof=True) as s:
        s.set_phases(phases(champ))
        timer = Timer(max(0.1,min(6,start+262-monotonic())),s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
            s.clear_interrupt()
        if ans is True:
            pos = {x for x in s.get_model() if x>0}
            B = np.zeros((n,n),dtype=np.int64)
            for (a,b),x in E.items(): B[a,b] = B[b,a] = x in pos
            assert show(i,B)==(0,0,0)
            record = 0,i,B
            break
        if ans is False:
            ok,steps,h = rup(cnf,s.prfile)
            print("branch proof",i,ok,steps,h,flush=True)
            if ok: checked.append(i)
        else:
            print("branch",i,"unresolved",s.accum_stats()["conflicts"],flush=True)
    if monotonic()>start+260: break
print("new checked UNSAT branches",checked,flush=True)
if record is not None and record[0]:
    print("best branch-respecting coloring (not a counterexample):",flush=True)
    show(record[1],record[2])
```
