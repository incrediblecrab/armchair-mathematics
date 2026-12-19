```python
from itertools import combinations
from collections import Counter
from hashlib import sha256
from time import monotonic
import gzip, json, tempfile
from pathlib import Path
import pysat
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4, Minisat22

graphs = [
    ([1,1,1,6,6,6,6,6],[164,84,11,196,162,81,42,25]),
    ([1,1,2,5,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,1,3,4,6,6,6,6],[138,69,50,49,140,76,162,81]),
    ([1,2,2,5,5,6,6,6],[134,81,41,84,42,148,138,97]),
    ([1,2,3,4,5,6,6,6],[134,73,49,50,76,140,146,97]),
]
def tuple_counts(word, rows, ell):
    # Each extension adds a previously unused vertex strictly inside the last edge.
    n = len(word)
    blue = {(i,j) for i,j in combinations(range(n),2)
            if not (rows[word[i]] >> word[j] & 1)}
    tri = sum(all(e not in blue for e in ((i,j),(i,k),(j,k)))
              for i,j,k in combinations(range(n),3))
    paths = {e:1 for e in blue}
    for r in range(2,ell):
        if r % 2:
            paths = {(i,j):sum(paths.get((i,b),0) for b in range(j+1,n)) for i,j in blue}
        else:
            paths = {(i,j):sum(paths.get((a,j),0) for a in range(i)) for i,j in blue}
    return n*(n-1)//2-len(blue),tri,sum(paths.values())

word32 = list(map(int,"03030330300301111111422424424242"))
print("32-vertex lower certificate (red edges, red triangles, blue AP14):",
      tuple_counts(word32,[18,5,10,20,9],14), flush=True)

def encode(w, rows, ell=14):
    n = sum(w)
    T = range(len(w))
    pool = IDPool()
    C = []
    X = [[pool.id(('X',i,t)) for t in T] for i in range(n)]
    for xi in X:
        C.append(xi[:])
        C.extend([-x,-y] for x,y in combinations(xi,2))
    for t in T:
        col = [xi[t] for xi in X]
        C.extend(CardEnc.equals(col,bound=w[t],vpool=pool,encoding=EncType.seqcounter).clauses)
    B = {}
    def blue(i,j):
        if (i,j) not in B:
            b = B[i,j] = pool.id(('B',i,j))
            for u,v in ((i,j),(j,i)):
                for t in T:
                    C.append([-X[u][t],b]+[X[v][s] for s in T if rows[t] >> s & 1])
                    C.append([-X[u][t],-b]+[X[v][s] for s in T if not (rows[t] >> s & 1)])
        return B[i,j]
    def flag(r,i,j):
        return pool.id(('F',r,i,j))
    # F(r,i,j): eligible to take ij as the r-th edge (if blue).
    # All starts, and all skips at every subsequent step, are unrestricted.
    for r in range(1,ell):
        odd = r%2
        for i in range(r//2,n):
            for j in range(i+ell-r,n-(r-1)//2):
                prefix = [] if r==1 else [-flag(r,i,j)]
                if r>1 and j-i>ell-r:
                    C.append(prefix+[flag(r,i+1-odd,j-odd)])
                b = blue(i,j)
                if r==ell-1:
                    C.append(prefix+[-b])
                else:
                    C.append(prefix+[-b,flag(r+1,i+odd,j-(1-odd))])
    return pool.top,C,X

def run(g):
    w,rows = graphs[g]
    nv,C,X = encode(w,rows)
    cnf = (f"p cnf {nv} {len(C)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in C)).encode()
    tick = monotonic()
    with Glucose4(bootstrap_with=C,with_proof=True) as S:
        S.conf_budget(90000)
        ans = S.solve_limited()
        print("graph",g+1,"CNF",nv,len(C),sha256(cnf).hexdigest(),
              "result",ans,"conflicts",S.accum_stats()["conflicts"],
              "seconds",round(monotonic()-tick,2),flush=True)
        if ans is None:
            return
        if ans:
            model = set(S.get_model())
            word = [next(t for t,x in enumerate(xi) if x in model) for xi in X]
            counts = tuple_counts(word,rows,14)
            mask = sum((rows[word[i]] >> word[j] & 1) << h
                       for h,(i,j) in enumerate(combinations(range(sum(w)),2)))
            print("WITNESS",word,hex(mask),counts,flush=True)
            assert counts[1:]==(0,0)
            return
        trace = S.get_proof()
    added = 0
    with Minisat22(bootstrap_with=C) as V:
        empty = False
        for line in trace:
            if line.startswith("d"):
                continue
            ls = list(map(int,line.split()))
            assert ls.pop()==0
            ok,_ = V.propagate(assumptions=[-x for x in ls])
            assert not ok, (g,added,line)
            added += 1
            if not ls:
                empty = True
                break
            V.add_clause(ls)
        assert empty
    proof = ("\n".join(trace)+"\n").encode()
    (out/f"g{g+1}.cnf.gz").write_bytes(gzip.compress(cnf,mtime=0))
    (out/f"g{g+1}.drup.gz").write_bytes(gzip.compress(proof,mtime=0))
    print("verified RUP additions",added,"proof bytes",len(proof),
          "proof sha256",sha256(proof).hexdigest(),flush=True)

out = Path(tempfile.mkdtemp(prefix="mc3-ap14-order-"))
print("PySAT",pysat.__version__,"certificate directory",out,flush=True)
for g in (4,3,2,1,0):
    run(g)
```
