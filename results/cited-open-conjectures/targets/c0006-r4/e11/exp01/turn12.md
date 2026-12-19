```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from hashlib import sha256
from time import monotonic
from shutil import which
import gzip
from pysat.solvers import Glucose4, Minisat22

graphs = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
out = Path(mkdtemp(prefix="mc3-ap14-mixed-cliques-"))

def encode(w,A):
    T = [t for t,m in enumerate(w) for _ in range(m)]
    V = range(len(T))
    pre = [i-T.index(t) for i,t in enumerate(T)]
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
                d = 13-r
                if o==-1 or (pre[i]>=(d+1)//2 and post[j]>=d//2):
                    f = -1
                elif r==1 or (T[i]==T[j] and j-i>=r):
                    f = o
                else:
                    f = var()
                    add(-f,o)
                F[r,i,j] = f
                if r==1: add(-o,f)
                if r>=3: add(-f,F[r-2,i,j])
    for m in range(1,256):
        if any(A[t]&m for t in range(8) if m>>t&1): continue
        if any(not A[t]&m for t in range(8) if not m>>t&1): continue
        I = [int(bool(m>>t&1)) for t in T]
        S = [i for i in V if I[i]]
        n = len(S)
        P = {}
        def ge(i,h):
            if h<=I[i]*pre[i]: return 1
            if h>n-I[i]*(1+post[i]): return -1
            if (i,h) not in P: P[i,h] = var()
            return P[i,h]
        # pos(i) counts clique members strictly before i, even for i outside S.
        for i in V:
            for h in range(1,n+1): add(-ge(i,h),ge(i,h-1))
            for j in V:
                if i==j or O[i][j]==-1 or not (I[i] or I[j]): continue
                for h in range(n+1):
                    add(-O[i][j],-ge(i,h),ge(j,h+I[i]))
        for i in V:
            for j in B[i]:
                o = O[i][j]
                if o==-1 or not (I[i] or I[j]): continue
                for r in range(1,14):
                    f = F[r,i,j]
                    first,second = (i,j) if r%2 else (j,i)
                    if I[second] and r>=2:
                        # The first endpoint need not be a clique member:
                        # after the first blue edge, take r-1 interior members.
                        gap = r-1+I[i]
                        for h in range(n-gap+1):
                            add(-o,ge(i,h+1),-ge(j,h+gap),f)
                    if I[first] and r<13:
                        # The second endpoint need not be in the clique either:
                        # all extra exterior edges attach through the first.
                        d = 13-r
                        add(-f,-ge(i,(d+1)//2),ge(j,n-I[j]-d//2+1))
    proj = len(C)
    for i in V:
        for j in B[i]:
            if O[i][j]==-1: continue
            for r in range(1,13):
                f = F[r,i,j]
                if f==-1: continue
                if pre[i]: add(-f,F[r,i-1,j])
                if post[j]: add(-f,F[r,i,j+1])
                if r%2:
                    for k in B[i]:
                        if k!=j: add(-f,-O[j][k],F[r+1,i,k])
                    for k in B[j]:
                        if k!=i: add(-f,-O[k][i],F[r,k,j])
                else:
                    for k in B[j]:
                        if k!=i: add(-f,-O[k][i],F[r+1,k,j])
                    for k in B[i]:
                        if k!=j: add(-f,-O[j][k],F[r,i,k])
    return C,nv,T,O,proj

def verify(C,trace):
    with Minisat22(bootstrap_with=C) as V:
        n = 0
        for line in trace:
            if line.startswith("d"): continue
            ls = list(map(int,line.split()))
            assert ls.pop()==0
            ok,_ = V.propagate(assumptions=[-x for x in ls])
            assert not ok,(n,line)
            n += 1
            if not ls: return n
            V.add_clause(ls)
    raise AssertionError("no contradiction")

def count(word,A):
    pairs = list(combinations(range(len(word)),2))
    blue = {e for e in pairs if not A[word[e[0]]]>>word[e[1]]&1}
    tri = sum(not any(e in blue for e in combinations(q,2))
              for q in combinations(range(len(word)),3))
    F = dict.fromkeys(blue,1)
    for r in range(2,14):
        if r%2: F = {(i,j):sum(F.get((i,b),0) for b in range(j+1,len(word))) for i,j in blue}
        else: F = {(i,j):sum(F.get((a,j),0) for a in range(i)) for i,j in blue}
    return hex(sum(int(e not in blue)<<h for h,e in enumerate(pairs))),tri,sum(F.values())

print("directory",out,"external checkers",[(x,which(x)) for x in ("drat-trim","gratgen","lrat-check")],flush=True)
for g in (4,3,2,1,0):
    w,A = graphs[g]
    C,nv,T,O,base = encode(w,A)
    for stage,clauses,budget in (("projection",C[:base],25000),("full",C,155000)):
        tick = monotonic()
        with Glucose4(bootstrap_with=clauses,with_proof=True) as S:
            S.conf_budget(budget)
            ans = S.solve_limited()
            conflicts = S.accum_stats()["conflicts"]
            print("graph",g+1,stage,"vars/clauses",nv,len(clauses),"result",ans,
                  "conflicts",conflicts,"seconds",round(monotonic()-tick,2),flush=True)
            if ans is None: continue
            if ans:
                M = set(S.get_model())
                order = sorted(range(33),key=lambda j:sum(O[i][j] in M for i in range(33)))
                word = [T[i] for i in order]
                result = count(word,A)
                print("order","".join(map(str,word)),"triangles/AP14",result[1:],flush=True)
                if result[1:]==(0,0):
                    print("WITNESS graph",g+1,"mask",result[0],flush=True)
                    raise SystemExit
                assert stage!="full"
                continue
            trace = S.get_proof()
        cnf = (f"p cnf {nv} {len(clauses)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in clauses)).encode()
        proof = ("\n".join(trace)+"\n").encode()
        for ext,data in (("cnf",cnf),("drup",proof)):
            (out/f"g{g+1}-{stage}.{ext}.gz").write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
        print("CNF SHA256",sha256(cnf).hexdigest(),"DRUP SHA256",sha256(proof).hexdigest(),
              "bytes",len(proof),flush=True)
        if conflicts<=55000:
            tick = monotonic()
            print("verified RUP additions",verify(clauses,trace),"seconds",round(monotonic()-tick,2),flush=True)
        break
```
