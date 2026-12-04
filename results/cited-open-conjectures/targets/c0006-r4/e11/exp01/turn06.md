```python
from itertools import combinations
from hashlib import sha256
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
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
out = Path(mkdtemp(prefix="mc3-ap14-projections-"))

def encode(w,A):
    n = sum(w)
    T = range(len(w))
    P = IDPool()
    one = P.id()
    C = [[one]]
    def add(*ls):
        if one not in ls:
            C.append([x for x in ls if x != -one])
    def exactly_one(xs):
        C.append(xs[:])
        C.extend([-x,-y] for x,y in combinations(xs,2))
    def multiplicity(xs,k):
        C.extend(CardEnc.equals(xs,bound=k,vpool=P,encoding=EncType.seqcounter).clauses)
    X = [[P.id() for t in T] for i in range(n)]
    for row in X:
        exactly_one(row)
    for t in T:
        multiplicity([row[t] for row in X],w[t])

    cliques = [tuple(t for t in T if m>>t&1) for m in range(1,1<<len(w))
               if sum(w[t] for t in T if m>>t&1)==13
               and not any(A[t]&m for t in T if m>>t&1)]
    path = [z for j in range(7) for z in (j,13-j)]
    apneighbors = [[] for _ in path]
    for u,v in zip(path,path[1:]):
        apneighbors[u].append(v)
        apneighbors[v].append(u)

    for S in cliques:
        # G(i,k): at least k clique members occupy positions strictly before i.
        G = {}
        def ge(i,k):
            if k<=max(0,13-(n-i)): return one
            if k>min(i,13): return -one
            if (i,k) not in G: G[i,k] = P.id()
            return G[i,k]
        Y = [[P.id() if t in S else -one for t in T] for _ in range(13)]
        for row in Y:
            exactly_one([row[t] for t in S])
        for t in S:
            multiplicity([row[t] for row in Y],w[t])
        for i in range(n):
            b = P.id()
            add(-b,*(X[i][t] for t in S))
            for t in S: add(-X[i][t],b)
            for k in range(1,14):
                g,h,f = ge(i,k),ge(i,k-1),ge(i+1,k)
                add(-g,f)
                add(-h,-b,f)
                add(-f,g,h)
                add(-f,g,b)
                add(-g,h)
            for gap in range(max(0,13-(n-i)),min(i,13)+1):
                outside_gap = (-ge(i,gap),ge(i,gap+1))
                if gap<13:
                    for t in S:
                        add(*outside_gap,-X[i][t],Y[gap][t])
                        add(*outside_gap,-b,-Y[gap][t],X[i][t])
                # Insert position i into the ordered 13-clique. Every required
                # edge is blue except possibly the one or two incident to i.
                js = [v-int(v>gap) for v in apneighbors[gap]]
                for t in T:
                    if t not in S:
                        add(*outside_gap,-X[i][t],
                            *(Y[j][u] for j in js for u in S if A[t]>>u&1))
    base = len(C)

    B = {}
    F = {}
    def blue(i,j):
        if (i,j) not in B:
            b = B[i,j] = P.id()
            for u,v in ((i,j),(j,i)):
                for t in T:
                    add(-X[u][t],b,*(X[v][s] for s in T if A[t]>>s&1))
                    add(-X[u][t],-b,*(X[v][s] for s in T if not A[t]>>s&1))
        return B[i,j]
    def flag(r,i,j):
        if r==1: return one
        if (r,i,j) not in F: F[r,i,j] = P.id()
        return F[r,i,j]
    for r in range(1,14):
        odd = r%2
        for i in range(r//2,n):
            for j in range(i+14-r,n-(r-1)//2):
                f = flag(r,i,j)
                if r>1 and j-i>14-r:
                    add(-f,flag(r,i+1-odd,j-odd))
                if r>=4 and j-i>=16-r:
                    add(-f,flag(r-2,i,j))
                b = blue(i,j)
                if r==13: add(-f,-b)
                else: add(-f,-b,flag(r+1,i+odd,j-1+odd))
    return C,X,base,cliques

def verify_word(word,A):
    pairs = list(combinations(range(len(word)),2))
    blue = {e for e in pairs if not A[word[e[0]]]>>word[e[1]]&1}
    tri = sum(all(e not in blue for e in combinations(q,2))
              for q in combinations(range(len(word)),3))
    F = dict.fromkeys(blue,1)
    for r in range(2,14):
        if r%2: F = {(i,j):sum(F.get((i,b),0) for b in range(j+1,len(word))) for i,j in blue}
        else: F = {(i,j):sum(F.get((a,j),0) for a in range(i)) for i,j in blue}
    return hex(sum(int(e not in blue)<<h for h,e in enumerate(pairs))),tri,sum(F.values())

def certify(C,trace,name):
    n = max(abs(v) for cl in C for v in cl)
    cnf = (f"p cnf {n} {len(C)}\n"+"".join(" ".join(map(str,cl))+" 0\n" for cl in C)).encode()
    proof = ("\n".join(trace)+"\n").encode()
    with Minisat22(bootstrap_with=C) as V:
        empty = False
        count = 0
        for line in trace:
            if line.startswith("d"): continue
            ls = list(map(int,line.split()))
            assert ls.pop()==0
            ok,_ = V.propagate(assumptions=[-x for x in ls])
            assert not ok,(name,count,line)
            count += 1
            if not ls:
                empty = True
                break
            V.add_clause(ls)
        assert empty
    for ext,data in (("cnf",cnf),("drup",proof)):
        (out/f"{name}.{ext}.gz").write_bytes(gzip.compress(data,compresslevel=1,mtime=0))
    print("CERTIFIED",name,"RUP",count,"CNF SHA256",sha256(cnf).hexdigest(),
          "DRUP SHA256",sha256(proof).hexdigest(),flush=True)

print("certificate run",out,flush=True)
for g in (4,3,2,1,0):
    w,A = graphs[g]
    C,X,base,cliques = encode(w,A)
    print("graph",g+1,"13-cliques",cliques,"clauses",base,len(C),flush=True)
    for stage,clauses,budget in (("cliques",C[:base],45000),("full",C,300000)):
        tick = monotonic()
        with Glucose4(bootstrap_with=clauses,with_proof=True) as S:
            S.conf_budget(budget)
            ans = S.solve_limited()
            print("graph",g+1,stage,ans,"conflicts",S.accum_stats()["conflicts"],
                  "seconds",round(monotonic()-tick,2),flush=True)
            if ans is True:
                model = set(S.get_model())
                word = [next(t for t,x in enumerate(row) if x in model) for row in X]
                vals = verify_word(word,A)
                print("order","".join(map(str,word)),"triangles/AP14",vals[1:],flush=True)
                if vals[1:]==(0,0):
                    print("WITNESS graph",g+1,"ordered red mask",vals[0],flush=True)
                    raise SystemExit
                assert stage!="full"
            if ans is False:
                certify(clauses,S.get_proof(),f"g{g+1}-{stage}")
                break
```
