```python
from itertools import product, combinations_with_replacement
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Randomize the four representatives of each p mod 64 independently.
# This still partitions ALL 256 cells, but avoids sheets in which most
# high-digit sums systematically fall outside the sheet.
start = monotonic()
def sums(a):
    x,y,z = a.T
    return np.stack((x+y,x+z,y+z,x+y+z), axis=1)

C = np.unique(sums(np.array(list(product(range(8),repeat=3))))//8,axis=0)
B = sums(np.array(list(product(range(2),repeat=3))))
D = np.array(list(product(range(4),repeat=4)))
base = np.array([64,16,4,1])
idx = {tuple(c):i for i,c in enumerate(C)}
T = []
for sign in (1,-1):
    tr = np.empty((len(C),256,8),int)
    for i,c in enumerate(C):
        for l,q in enumerate(B):
            v = c+q
            tr[i,:,l] = 256*idx[tuple(v//2)] + ((D+sign*(q-v%2))%4)@base
    T.append(tr.reshape(-1,8))
ear = np.full((len(C),len(C),256),99,np.int8)
for i in range(len(C)):
    seen = np.zeros(256*len(C),bool)
    seen[256*i] = True
    for k in range(10):
        for j,f in enumerate(C):
            row = seen[256*j + ((D+(k%2)*f)%4)@base]
            assert np.all(row[ear[i,j]<k])
            ear[i,j,row] = np.minimum(ear[i,j,row],k)
        nxt = np.zeros_like(seen)
        nxt[T[k%2][seen].ravel()] = True
        seen = nxt
assert ear.max()==9
g = np.array(list(combinations_with_replacement(range(64),3)))
ci = np.array([idx[tuple(c)] for c in sums(g%8)//8])
c = C[ci]
one = np.uint64(1)<<np.arange(64,dtype=np.uint64)
singles = np.bitwise_or.reduce(one[g],axis=1)
patterns = []
for j,f in enumerate(C):
    raw = sums(g)+8*(f-c)
    p = raw%64
    masks = singles | np.bitwise_or.reduce(one[p],axis=1)
    patterns.append((p,raw//64,masks))
m,inv = np.unique(np.concatenate([t[2] for t in patterns]),return_inverse=True)
inv = inv.reshape(len(C),-1)
def earliest(H):
    # Actual normalized label is P=p+64*H[p].
    Hsum = sums(H[g])
    w = np.full(len(m),99,np.int8)
    for j,(p,wrap,_) in enumerate(patterns):
        d = (H[p]-Hsum-wrap)%4
        np.minimum.at(w,inv[j],ear[ci,j,d@base])
    return w

def brute(H):
    # Independent physical oracle for the first randomized sheet at k=1.
    N,Q = 512,16
    L = {}
    for p in range(64):
        P = p+64*int(H[p])
        for u in (0,1):
            x = (P%8+8*u+Q*(9*(P//8)+8*u))%N
            assert x not in L
            L[x] = p
    E = set()
    for x,y,z in combinations_with_replacement(L,3):
        s = ((x+y)%N,(x+z)%N,(y+z)%N,(x+y+z)%N)
        if all(v in L for v in s):
            E.add(sum(1<<p for p in {L[t] for t in (x,y,z)+s}))
    return E

card = CardEnc.atleast(list(range(1,65)),41,top_id=64,encoding=EncType.cardnetwrk)
def clause(v):
    out = []
    while v:
        t = v&-v
        out.append(-t.bit_length())
        v ^= t
    return out
width = np.array([int(v).bit_count() for v in m],np.uint8)
rng = np.random.default_rng(20261202)
def decide(w,k,budget):
    ids = np.flatnonzero(w<=k)
    masks = m[ids]
    # Start with small forbidden sets. Separate cardinality-feasible
    # models against ALL edges. A reported SAT is an actual 41-cell
    # independent set on the sheet, not merely a model of a relaxation.
    small = width[ids]<=4
    with Solver(name='cadical195',bootstrap_with=card.clauses) as s:
        for v in masks[small].tolist():
            s.add_clause(clause(v))
        loaded = small.copy()
        for iteration in range(70):
            if monotonic()-start>273:
                return "TIME"
            s.conf_budget(budget if iteration>=12 else min(1800,budget))
            ok = s.solve_limited()
            if ok is False:
                return "UNSAT"
            if ok is True:
                A = np.uint64(sum(1<<(x-1) for x in s.get_model() if 1<=x<=64))
                violations = np.flatnonzero((A&masks)==masks)
                if len(violations)==0:
                    return "SAT"
                assert not loaded[violations].any()
                add = violations if len(violations)<=350 else rng.choice(violations,350,replace=False)
            else:
                if loaded.all():
                    if iteration<12:
                        continue
                    return "UNKNOWN"
                add = np.flatnonzero(~loaded)
            for v in masks[add].tolist():
                s.add_clause(clause(v))
            loaded[add] = True
            if iteration==11 and not loaded.all():
                for v in masks[~loaded].tolist():
                    s.add_clause(clause(v))
                loaded[:] = True
    return "UNKNOWN"

best = 6
for mode in ("independent","by_high_digit","affine9","independent2"):
    if monotonic()-start>257:
        break
    if mode.startswith("independent"):
        perm = np.array([rng.permutation(4) for _ in range(64)])
    elif mode=="by_high_digit":
        perm = np.repeat([rng.permutation(4) for _ in range(8)],8,axis=0)
    else:
        p = np.arange(64)
        # 9 is a unit; convert the four disjoint dilated blocks to
        # representative functions indexed by P mod 64.
        perm = np.empty((64,4),int)
        for t in range(4):
            P = 9*(p+64*t)%256
            perm[P%64,t] = P//64
    assert np.all(np.sort(perm,axis=1)==np.arange(4))
    ws = [earliest(H) for H in perm.T]
    if mode=="independent":
        assert brute(perm[:,0])==set(m[ws[0]<=1].tolist())
        print("k=1 independent physical edge check passed",flush=True)
    for k in (3,4,5,2,1):
        if k>=best or monotonic()-start>263:
            continue
        results = []
        for b,w in enumerate(ws):
            ans = decide(w,k,16000 if k>=4 else 10000)
            results.append(ans)
            print("partition",mode,"k",k,"sheet",b,
                  "edges",np.count_nonzero(w<=k),"goal 41",ans,flush=True)
            if ans!="UNSAT":
                break
        if results==["UNSAT"]*4:
            best=k
            print("all 161-cell masks excluded for every k >=",k,
                  "sheet lifts",["".join(map(str,H)) for H in perm.T],flush=True)
print("certified cutoff including previous contiguous-sheet result:",best,flush=True)
```
