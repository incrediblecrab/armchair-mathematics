```python
from itertools import combinations, product, pairwise
from functools import cache
from collections import Counter
from time import monotonic
from math import comb
import hashlib
import numpy as np
from pysat.solvers import Glucose3, Minisat22

bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
seed = [[False]*22 for _ in range(22)]
for (u,v),b in zip(combinations(range(22),2),bits,strict=True):
    seed[u][v] = seed[v][u] = b=="1"

def zig(s, low=True):
    return tuple(s[i//2 if (i%2==0)==low else -1-i//2] for i in range(len(s)))

@cache
def window(n,a,f):
    w = tuple(range(a,a+n))
    return w[::-1] if f else w

@cache
def ends(w,h):
    return {(p[0],p[-1]):p for p in combinations(range(len(w)),h)
            if all(seed[w[i]][w[j]] for i,j in pairwise(p))}

def red_clauses(L,R):
    clauses = set()
    for h in range(1,5):
        for i,k in ends(L,h):
            for j,l in ends(R,5-h):
                x,y = 1+14*k+j,1+14*i+l
                assert x!=y
                clauses.add(tuple(sorted((-x,-y))))
    return sorted(clauses)

# t = number of cross edges in the low-first traversal. They form a prefix;
# the remaining 6-t edges stay in the side of the prefix's last vertex.
bank = {}
for t in range(1,7):
    l = np.array(list(combinations(range(13),1+t//2)),dtype=np.uint8)
    r = np.array(list(combinations(range(14),(t+1)//2)),dtype=np.uint8)[:,::-1]
    bank[t] = np.stack([1+14*l[:,None,(i+1)//2]+r[None,:,i//2]
                        for i in range(t)],axis=-1).reshape(-1,t)

@cache
def projected(w,t):
    anchors = set()
    for s in combinations(range(len(w)),7-t):
        p = zig(s,low=(t%2==0))
        if all(not seed[w[i]][w[j]] for i,j in pairwise(p)):
            anchors.add(p[0])
    A = bank[t]
    if len(anchors)==len(w):
        return A
    end = (A[:,-1]-1)%14 if t%2 else (A[:,-1]-1)//14
    return A[np.isin(end,list(anchors))]

def audit_unsat(cnf):
    # Independent unit-propagation replay; deletions can be ignored for RUP.
    with Glucose3(bootstrap_with=cnf,with_proof=True) as prover:
        assert not prover.solve()
        proof = prover.get_proof()
    added = 0
    with Minisat22(bootstrap_with=cnf) as check:
        for line in proof:
            if line.startswith("d"):
                continue
            c = list(map(int,line.split()))
            assert c.pop()==0
            assert not check.propagate(assumptions=[-x for x in c])[0]
            check.add_clause(c)
            added += 1
        assert not check.propagate()[0]
    return added

def audit_candidate(L,R,blue):
    H = [[False]*27 for _ in range(27)]
    for i,j in combinations(range(27),2):
        H[i][j] = H[j][i] = (seed[L[i]][L[j]] if j<13 else
                              seed[R[i-13]][R[j-13]] if i>=13 else
                              not blue[1+14*i+j-13])
    red5 = sum(all(H[i][j] for i,j in pairwise(s+s[:1]))
               for s in combinations(range(27),5))
    blue7 = sum(all(not H[i][j] for i,j in pairwise((a,g,b,f,c,e,d)))
                for a,b,c,d,e,f,g in combinations(range(27),7))
    print("CANDIDATE census",comb(27,5),red5,comb(27,7),blue7,flush=True)
    assert (red5,blue7)==(0,0)
    print("351 bits:", "".join(str(int(H[i][j])) for i,j in combinations(range(27),2)),flush=True)

def test(key):
    a,b,f,g = key
    L,R = window(13,a,f),window(14,b,g)
    cnf = red_clauses(L,R)
    nr = len(cnf)
    levels = [projected(R if t%2 else L,t) for t in range(1,7)]
    widest = rounds = 0
    with Glucose3(bootstrap_with=cnf) as S:
        S.set_phases(list(range(1,183)))
        while monotonic()<limit:
            S.conf_budget(12000)
            sat = S.solve_limited()
            if sat is None:
                return "budget",nr,len(cnf)-nr,widest,rounds,0
            if not sat:
                return "UNSAT",nr,len(cnf)-nr,widest,rounds,audit_unsat(cnf)
            blue = np.ones(183,dtype=bool)
            blue[[x for x in S.get_model() if x>0]] = False
            for t,A in enumerate(levels,1):
                hit = blue[A[:,0]]
                for i in range(1,t):
                    hit &= blue[A[:,i]]
                ix = np.flatnonzero(hit)
                if len(ix):
                    if len(ix)>512:
                        ix = ix[np.arange(512)*len(ix)//512]
                    batch = A[ix].tolist()
                    S.append_formula(batch)
                    cnf.extend(batch)
                    widest = max(widest,t)
                    rounds += 1
                    break
            else:
                audit_candidate(L,R,blue)
                return "SAT",nr,len(cnf)-nr,widest,rounds,0
    return "time",nr,len(cnf)-nr,widest,rounds,0

limit = monotonic()+247
keys = [(a,b,f,g) for a,b in [(0,8)]+[p for p in product(range(10),range(9)) if p!=(0,8)]
        for f,g in product(range(2),repeat=2)]
results = {}
for key in keys:
    results[key] = v = test(key)
    if len(results)<=4 or len(results)%60==0 or v[0]!="UNSAT":
        print("join",len(results),key,v,flush=True)
    if v[0] in ("SAT","time") or monotonic()>=limit:
        break
print("status counts",Counter(v[0] for v in results.values()))
u = [v for v in results.values() if v[0]=="UNSAT"]
if u:
    print("largest blue clause size used",sorted(Counter(v[3] for v in u).items()))
    print("red clauses / blue clauses / rounds / checked RUP additions: ranges",
          [(min(v[i] for v in u),max(v[i] for v in u)) for i in (1,2,4,5)])
    print("total checked additions",sum(v[5] for v in u))
print("unfinished keys",[k for k in keys if k not in results or results[k][0] not in ("SAT","UNSAT")][:20])
```
