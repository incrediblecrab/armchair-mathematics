```python
from itertools import combinations
from hashlib import sha256
from time import monotonic
from tempfile import mkdtemp
from pathlib import Path
import gzip
from pysat.solvers import Glucose4, Minisat22

graphs = [
 ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
 ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
 ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
 ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
 ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97])]
out = Path(mkdtemp(prefix="mc3-ap14-relative-order-"))

def encode(w,A):
    T = [t for t,m in enumerate(w) for _ in range(m)]
    V = range(len(T))
    earlier = [T[:i].count(t) for i,t in enumerate(T)]
    later = [m-e-1 for e,m in zip(earlier,(w[t] for t in T))]
    C = [[1]]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if 1 not in xs:
            C.append([x for x in xs if x!=-1])
    O = [[-1]*len(V) for _ in V]
    for i,j in combinations(V,2):
        o = 1 if T[i]==T[j] else var()
        O[i][j], O[j][i] = o,-o
    for i,j,k in combinations(V,3):
        add(-O[i][j],-O[j][k], O[i][k])
        add( O[i][j], O[j][k],-O[i][k])
    blue = [[j for j in V if i!=j and not A[T[i]]>>T[j]&1] for i in V]
    F = {}
    for i in V:
        for j in blue[i]:
            o = O[i][j]
            odd = 2*min(earlier[i],later[j])+1
            even = 2*min(earlier[i],later[j]+1)
            for r in range(1,14):
                if r==13:
                    f = -1
                    if odd>=13: add(-o)
                elif o==-1 or r<=(odd if r%2 else even):
                    f = o
                else:
                    f = var()
                    add(-f,o)
                    if r>=3: add(-f,F[r-2,i,j])
                F[r,i,j] = f
    for i in V:
        for j in blue[i]:
            if O[i][j]==-1: continue
            for r in range(1,13):
                f = F[r,i,j]
                # Shrinking an edge at either end to its next twin
                # preserves the traversal whenever the endpoints stay ordered.
                if earlier[j] and j-1!=i:
                    add(-f,-O[i][j-1],F[r,i,j-1])
                if later[i] and i+1!=j:
                    add(-f,-O[i+1][j],F[r,i+1,j])
                if r%2:
                    for k in blue[j]:
                        if k!=i:
                            add(-f,-O[i][k],-O[k][j],F[r+1,k,j])
                else:
                    for k in blue[i]:
                        if k!=j:
                            add(-f,-O[k][j],-O[i][k],F[r+1,i,k])
    return C,nv,T,O

def counts(word,A):
    pairs = list(combinations(range(len(word)),2))
    blue = {e for e in pairs if not A[word[e[0]]]>>word[e[1]]&1}
    tri = sum(all(e not in blue for e in combinations(q,2))
              for q in combinations(range(len(word)),3))
    F = dict.fromkeys(blue,1)
    for r in range(2,14):
        if r%2: F = {(i,j):sum(F.get((i,b),0) for b in range(j+1,len(word))) for i,j in blue}
        else: F = {(i,j):sum(F.get((a,j),0) for a in range(i)) for i,j in blue}
    return hex(sum(int(e not in blue)<<h for h,e in enumerate(pairs))),tri,sum(F.values())

print("directory",out,flush=True)
for g in (2,0,1,3,4):
    w,A = graphs[g]
    C,nv,T,O = encode(w,A)
    cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    tick = monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(210000)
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
