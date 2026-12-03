```python
from itertools import product, combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

# Disk order: x,y,X,z,Y,Z. Disk i starts at vertex off[i].
off = (0,11,16,27,32,43)
C = [(i,(i+1)%5) for i in range(5)]
P = C + [(4,5),(5,6),(6,0),(6,7),(7,8),(8,1),(8,9),(9,10),(10,2)]
ports = [(3,5,7,9,10), tuple(range(5))]
edges = [P,C]
refl = (0,1,8,7,6,5,4,3,2,10,9)
assert {frozenset((refl[u],refl[v])) for u,v in P} == {frozenset(e) for e in P}
assert tuple(refl[v] for v in ports[0]) == tuple(ports[0][(2-j)%5] for j in range(5))

eq = (0,1,2,4)
rot = {3:eq, 5:eq[::-1]}
for j,i in enumerate(eq):
    rot[i] = (3,eq[j-1],5,eq[(j+1)%4])
slots = []
for i in range(6):
    row = []
    for j in rot[i]:
        a,b = sorted((i,j))
        copies = ((0,1) if i==a else (1,0)) if j==(i^1) else (0,)
        row.extend((a,b,c) for c in copies)
    slots.append(row)
ext = sorted({e for row in slots for e in row if e[0]//2 != e[1]//2})
assert len(ext)==9 and all(len(row)==5 for row in slots)

def attachment(K):
    E = [(off[i]+a,off[i]+b) for i in range(6) for a,b in edges[i%2]]
    ends = {}
    for i,row in enumerate(slots):
        shift = K[i//2] if i%2==0 else 0
        for s,e in enumerate(row):
            ends.setdefault(e,[]).append(off[i]+ports[i%2][(s+shift)%5])
    E += [tuple(ab) for ab in ends.values()]
    assert len({tuple(sorted(e)) for e in E})==72
    return E

# Exact occupied-port masks, followed by allowed-port closure for seam pricing.
local = []
for t,n in enumerate((11,5)):
    ms = [m for m in range(1<<n) if all(not (m>>a & m>>b & 1) for a,b in edges[t])]
    sig = [sum(((m>>v)&1)<<j for j,v in enumerate(ports[t])) for m in ms]
    groups = {s:np.array([j for j,v in enumerate(sig) if v==s]) for s in sorted(set(sig))}
    bits = np.array([[(m>>j)&1 for j in range(n)] for m in ms],dtype=np.int64)
    local.append((ms,groups,bits))
assert [len(x[1]) for x in local]==[24,11]

# Each matched pair of disks has six external seams and two internal seams.
# Orient a seam toward its only endpoint allowed to be selected (neither is fine).
pairdata = []
for g in range(3):
    inc = [e for e in ext if e[0]//2==g or e[1]//2==g]
    ids = [ext.index(e) for e in inc]
    gather = np.array([sum(((m>>j)&1)<<h for h,j in enumerate(ids)) for m in range(512)])
    key = inc + [(2*g,2*g+1,c) for c in (0,1)]
    arr = []
    for i in (2*g,2*g+1):
        arr.append(np.array([[
            sum(((((b+64*d)>>key.index(e))&1)==int(i==e[1]))<<s
                for s,e in enumerate(slots[i]))
            for d in range(4)] for b in range(64)]))
    pairdata.append((gather,*arr))

def oracle(K,w):
    val, pick = [], []
    for i in range(6):
        ms,groups,bits = local[i%2]
        scores = bits @ np.asarray(w[off[i]:off[i]+bits.shape[1]])
        best = {s:int(js[np.argmax(scores[js])]) for s,js in groups.items()}
        k = K[i//2] if i%2==0 else 0
        choice = []
        for b in range(32):
            allow = ((b<<k)|(b>>(5-k))) & 31
            choice.append(max((j for s,j in best.items() if not s & ~allow),
                              key=scores.__getitem__))
        val.append(scores[choice])
        pick.append([ms[j] for j in choice])
    tables, args = [], []
    for g,(gather,a,b) in enumerate(pairdata):
        T = val[2*g][a]+val[2*g+1][b]
        tables.append(T.max(axis=1)[gather])
        args.append(T.argmax(axis=1))
    joint = sum(tables)
    h = int(np.argmax(joint))
    M = 0
    for g,(gather,a,b) in enumerate(pairdata):
        j = gather[h]
        d = args[g][j]
        M |= pick[2*g][a[j,d]] << off[2*g]
        M |= pick[2*g+1][b[j,d]] << off[2*g+1]
    return joint[h], M

def coloring(E,q,b):
    # At least b colors per vertex; thin the labels after solving.
    def lit(v,j): return 1+q*v+j
    cnf = [[lit(v,j) for j in J] for v in range(48)
           for J in combinations(range(q),q-b+1)]
    cnf += [[-lit(u,j),-lit(v,j)] for u,v in E for j in range(q)]
    if (q,b)==(5,2):
        # A saturated pentagon uses all five distinct independent pairs once.
        for i in range(5):
            for j in range(5):
                cnf.append([lit(11+i,j) * (1 if j in (i,(i+2)%5) else -1)])
    else:
        for v,start in ((11,0),(12,b)):
            for j in range(q):
                cnf.append([lit(v,j) * (1 if start<=j<start+b else -1)])
    with Solver(name='g4',bootstrap_with=cnf) as S:
        if not S.solve(): return None
        pos = set(x for x in S.get_model() if x>0)
    masks = [sum(1<<j for j in [j for j in range(q) if lit(v,j) in pos][:b])
             for v in range(48)]
    assert all(m.bit_count()==b for m in masks) and all(not(masks[u]&masks[v]) for u,v in E)
    return masks

hist = Counter()
miss5,miss8 = [],[]
examples = {}
for K in product(range(5), repeat=3):
    E = attachment(K)
    A,M = oracle(K,[1]*48)
    assert M.bit_count()==A and all(not(M>>a & M>>b & 1) for a,b in E)
    # This feasible normalized LP weight gives A/W=2/5 in every orientation.
    w = [int(11<=v<16) for v in range(48)]
    assert oracle(K,w)[0]==2
    cert = coloring(E,5,2)
    if cert is not None:
        kind = '5:2'
    else:
        miss5.append(K)
        cert = coloring(E,8,3)
        kind = '8:3' if cert is not None else 'unresolved'
        if cert is None: miss8.append(K)
    hist[int(A),kind] += 1
    if kind not in examples:
        examples[kind]=(K,cert)
        print("first",kind,K,"alpha",int(A),"vertex color masks",cert,flush=True)
print("joint counts (alpha, certificate type)",sorted(hist.items()))
print("no 5:2 coloring",len(miss5),miss5)
print("no 8:3 certificate after 5:2 miss",len(miss8),miss8)
```
