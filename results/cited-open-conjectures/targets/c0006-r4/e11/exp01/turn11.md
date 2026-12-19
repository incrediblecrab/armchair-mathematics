```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
import gzip
from pysat.solvers import Glucose4, Minisat22

graphs = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
out = Path(mkdtemp(prefix="mc3-ap14-outward-"))

def encode(w,A):
    T = [t for t,m in enumerate(w) for _ in range(m)]
    V = range(len(T))
    first = [T.index(t) for t in range(8)]
    pre = [i-first[t] for i,t in enumerate(T)]
    post = [w[t]-1-pre[i] for i,t in enumerate(T)]
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if 1 in xs: return
        c = list(dict.fromkeys(x for x in xs if x!=-1))
        if not any(-x in c for x in c): C.append(c)
    O = [[-1]*len(V) for _ in V]
    for i,j in combinations(V,2):
        o = 1 if T[i]==T[j] else var()
        O[i][j],O[j][i] = o,-o
    for i,j,k in combinations(V,3):
        add(-O[i][j],-O[j][k],O[i][k])
        add(O[i][j],O[j][k],-O[i][k])

    B = [[j for j in V if i!=j and not A[T[i]]>>T[j]&1] for i in V]
    F = {}
    for i in V:
        for j in B[i]:
            o = O[i][j]
            for r in range(1,14):
                # r edges going inward from the two fixed outer endpoints:
                # left-first for odd r, right-first for even r.
                d = 13-r
                cannot = (pre[i]>=(d+1)//2 and post[j]>=d//2)
                if o==-1 or cannot:
                    f = -1
                elif r==1 or (T[i]==T[j] and j-i>=r):
                    f = o
                else:
                    f = var()
                    add(-f,o)
                F[r,i,j] = f
                if r==1: add(-o,f)
                if r>=3: add(-f,F[r-2,i,j])
    for i in V:
        for j in B[i]:
            if O[i][j]==-1: continue
            for r in range(1,13):
                f = F[r,i,j]
                if f==-1: continue
                if pre[i]: add(-f,F[r,i-1,j])
                if post[j]: add(-f,F[r,i,j+1])
                # Grow OUTWARD. The source endpoints are already ordered,
                # so only one more comparison is needed, not two.
                if r%2:
                    for k in B[i]:
                        if k!=j: add(-f,-O[j][k],F[r+1,i,k])
                else:
                    for k in B[j]:
                        if k!=i: add(-f,-O[k][i],F[r+1,k,j])

    maximal = [m for m in range(1,256)
               if all(not A[t]&m for t in range(8) if m>>t&1)
               and all(A[t]&m for t in range(8) if not m>>t&1)]
    for m in maximal:
        S = [v for v in V if m>>T[v]&1]
        n = len(S)
        P = {}
        def ge(i,h):
            if h<=pre[i]: return 1
            if h>n-1-post[i]: return -1
            if (i,h) not in P: P[i,h] = var()
            return P[i,h]
        # All members get distinct positions 0,...,n-1 in the projected order.
        for i in S:
            for h in range(1,n): add(-ge(i,h),ge(i,h-1))
            for j in S:
                if i==j or O[i][j]==-1: continue
                for h in range(n):
                    add(-O[i][j],-ge(i,h),ge(j,h+1))
                for r in range(2,min(n,14)):
                    f = F[r,i,j]
                    # If their clique positions differ by >= r, all required
                    # interior vertices can come from the same blue clique.
                    for h in range(n-r):
                        add(ge(i,h+1),-ge(j,h+r),f)
                    # Enough exterior clique vertices can instead extend any
                    # such r-edge path to the forbidden left-first 13 edges.
                    d = 13-r
                    add(-f,-ge(i,(d+1)//2),ge(j,n-d//2))
    return C,nv,T,O

def counts(word,A):
    pairs = list(combinations(range(len(word)),2))
    red = {e for e in pairs if A[word[e[0]]]>>word[e[1]]&1}
    blue = set(pairs)-red
    tri = sum(all(e in red for e in combinations(q,2))
              for q in combinations(range(len(word)),3))
    F = dict.fromkeys(blue,1)
    for r in range(2,14):
        if r%2: F = {(i,j):sum(F.get((i,b),0) for b in range(j+1,len(word))) for i,j in blue}
        else: F = {(i,j):sum(F.get((a,j),0) for a in range(i)) for i,j in blue}
    return hex(sum(int(e in red)<<h for h,e in enumerate(pairs))),tri,sum(F.values())

print("certificate run",out,flush=True)
for g in (0,4,3,1,2):
    w,A = graphs[g]
    C,nv,T,O = encode(w,A)
    cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    tick = monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(680000)
        ans = S.solve_limited()
        print("graph",g+1,"CNF",nv,len(C),sha256(cnf).hexdigest(),"result",ans,
              "conflicts",S.accum_stats()["conflicts"],"seconds",round(monotonic()-tick,2),flush=True)
        if ans is None:
            continue
        if ans:
            model = set(S.get_model())
            order = sorted(range(33),key=lambda j:sum(O[i][j] in model for i in range(33)))
            word = [T[i] for i in order]
            result = counts(word,A)
            print("WITNESS",word,result,flush=True)
            assert result[1:]==(0,0)
            break
        trace = S.get_proof()
    added,empty = 0,False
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
    for ext,data in (("cnf",cnf),("drup",proof)):
        (out/f"g{g+1}.{ext}.gz").write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
    print("verified RUP additions",added,"proof bytes",len(proof),
          "proof SHA256",sha256(proof).hexdigest(),flush=True)
```
