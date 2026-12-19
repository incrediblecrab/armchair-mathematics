```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
import gzip
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

graphs = [
 ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
 ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
 ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
 ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
 ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
out = Path(mkdtemp(prefix="mc3-ap14-capacity-"))

def encode(w,A):
    n = sum(w)
    T = range(len(w))
    P = IDPool()
    C = []
    def card(lits,k,atleast):
        if atleast and k<=0 or not atleast and k>=len(lits): return
        if atleast and k==len(lits):
            C.extend([x] for x in lits)
        elif not atleast and k==0:
            C.extend([-x] for x in lits)
        else:
            f = CardEnc.atleast if atleast else CardEnc.atmost
            C.extend(f(lits,bound=k,vpool=P,encoding=EncType.seqcounter).clauses)
    X = [[P.id() for t in T] for i in range(n)]
    for row in X:
        C.append(row[:])
        C.extend([-a,-b] for a,b in combinations(row,2))
    for t in T:
        col = [row[t] for row in X]
        card(col,w[t],True)
        card(col,w[t],False)
    B = {}
    for i,j in combinations(range(n),2):
        b = B[i,j] = P.id()
        for u,v in ((i,j),(j,i)):
            for t in T:
                C.append([-X[u][t],b]+[X[v][s] for s in T if A[t]>>s&1])
                C.append([-X[u][t],-b]+[X[v][s] for s in T if not A[t]>>s&1])

    red = sum(w[t]*w[s] for t,s in combinations(T,2) if A[t]>>s&1)
    slack = red-210
    assert 0<=slack<=4

    # For each terminal and side, each attainable length of that parity
    # supplies one slot. Distinct blue edges have distinct occupied slots.
    # An unfillable slot consumes one unit of the GLOBAL slack.
    missing = []
    for v in range(n):
        for side in (0,1):
            L = [B[i,v] for i in range(v)] if side==0 else [B[v,j] for j in range(v+1,n)]
            cap = min(6,v,n-v) if side==0 else min(6,v,n-1-v)
            if not cap: continue
            # At large distances at least cap blue neighbors follow from d_R<=13.
            if len(L)-13>=cap: continue
            extra = [P.id() for _ in range(min(cap,slack))]
            missing.extend(extra)
            card(L+extra,cap,True)
    card(missing,slack,False)
    # On each of the two outer sevens, EVERY internal red edge leaves a
    # distinct slot vacant: at the right terminal on the left, and vice versa.
    outer = [-B[i,j] for rg in (range(7),range(n-7,n)) for i,j in combinations(rg,2)]
    card(outer,slack,False)

    # Reachability of inward traversals; skipping is independent of edge color.
    F = {}
    def flag(r,i,j):
        if (r,i,j) not in F: F[r,i,j] = P.id()
        return F[r,i,j]
    for r in range(1,14):
        odd = r%2
        for i in range(r//2,n):
            for j in range(i+14-r,n-(r-1)//2):
                pre = [] if r==1 else [-flag(r,i,j)]
                if r>1 and j-i>14-r:
                    C.append(pre+[flag(r,i+1-odd,j-odd)])
                if r==13: C.append(pre+[-B[i,j]])
                else: C.append(pre+[-B[i,j],flag(r+1,i+odd,j-(1-odd))])
    return P.top,C,X,red,slack

def count(word,A):
    n = len(word)
    red = [(i,j) for i,j in combinations(range(n),2) if A[word[i]]>>word[j]&1]
    R = set(red)
    B = set(combinations(range(n),2))-R
    dp = dict.fromkeys(B,1)
    for r in range(2,14):
        if r%2: dp = {(i,j):sum(dp.get((i,b),0) for b in range(j+1,n)) for i,j in B}
        else: dp = {(i,j):sum(dp.get((a,j),0) for a in range(i)) for i,j in B}
    tri = sum((i,j) in R and (i,k) in R and (j,k) in R for i,j,k in combinations(range(n),3))
    mask = sum(int(e in R)<<h for h,e in enumerate(combinations(range(n),2)))
    return hex(mask),tri,sum(dp.values())

print("certificate run",out,flush=True)
for g in (4,3,2,1,0):
    w,A = graphs[g]
    nv,C,X,red,slack = encode(w,A)
    cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    tick = monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(330000)
        ans = S.solve_limited()
        print("graph",g+1,"red",red,"slack",slack,"CNF",nv,len(C),sha256(cnf).hexdigest(),
              "result",ans,"conflicts",S.accum_stats()["conflicts"],"seconds",round(monotonic()-tick,2),flush=True)
        if ans is None:
            continue
        if ans:
            model = set(S.get_model())
            word = [next(t for t,x in enumerate(row) if x in model) for row in X]
            vals = count(word,A)
            print("WITNESS",word,vals,flush=True)
            assert vals[1:]==(0,0)
            break
        trace = S.get_proof()
    added = 0
    empty = False
    with Minisat22(bootstrap_with=C) as V:
        for line in trace:
            if line.startswith("d"): continue
            ls = list(map(int,line.split()))
            assert ls.pop()==0
            ok,_ = V.propagate(assumptions=[-x for x in ls])
            assert not ok,(g,added,line)
            added += 1
            if not ls:
                empty = True
                break
            V.add_clause(ls)
    assert empty
    proof = ("\n".join(trace)+"\n").encode()
    (out/f"g{g+1}.cnf.gz").write_bytes(gzip.compress(cnf,compresslevel=1,mtime=0))
    (out/f"g{g+1}.drup.gz").write_bytes(gzip.compress(proof,compresslevel=1,mtime=0))
    print("verified RUP additions",added,"proof bytes",len(proof),"sha256",sha256(proof).hexdigest(),flush=True)
```
