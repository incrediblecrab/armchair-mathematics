```python
import itertools as it
import multiprocessing as mp
import time
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

S = (7, 7, 6, 7, 7, 6)
B = [tuple(range(sum(S[:i]), sum(S[:i+1]))) for i in range(6)]
zig = (0, 9, 1, 8, 2, 7, 3, 6, 4, 5)

def certify(m, cut):
    A = [np.array([[(v >> j) & 1 for j in range(S[(i+1)%6])] for v in rows],
                  dtype=np.int64) for i, rows in enumerate(m)]
    G = np.zeros((40, 40), dtype=np.int64)
    for i in range(6):
        a,b,c,d = [A[(i+h)%6] for h in (2,3,4,5)]
        for h,Q in ((1,A[i]), (2,(a@b@c@d == 0).T),
                    (3,np.ones((S[i], S[(i+3)%6]), dtype=np.int64))):
            ix = B[(i+h)%6]
            G[np.ix_(B[i],ix)] = Q
            G[np.ix_(ix,B[i])] = Q.T
    v = [(cut+j)%40 for j in range(40)]
    U = np.triu(G[np.ix_(v,v)], 1)
    red = np.triu(1-U, 1)
    L = H = red
    for _ in range(3,11):
        L,H = red*(H[::-1].cumsum(0)[::-1]-H), red*(L.cumsum(1)-L)
    return int(L.sum()), int(H.sum()), int((U*(U@U@U@U)).sum())

def run(cut):
    start = time.monotonic()
    V = [(cut+j)%40 for j in range(40)]
    blocks = sorted(B,key=lambda b:(b[0]-cut)%40)
    assert list(it.chain.from_iterable(blocks)) == V
    E = {}
    n = 1
    clauses = [[1]]
    def var():
        nonlocal n
        n += 1
        return n
    def add(*ls):
        if 1 not in ls:
            clauses.append([x for x in ls if x != -1])
    def edge(x,y):
        return E[min(x,y),max(x,y)]
    for i in range(6):
        for j in range(i,6):
            dist = min(j-i,6-j+i)
            for x,y in it.product(B[i],B[j]):
                if x < y:
                    E[x,y] = -1 if dist == 0 else 1 if dist == 3 else var()
    T = {}
    for i in range(6):
        for x,z in it.product(B[i],B[(i+2)%6]):
            t = T[x,z] = var()
            for y in B[(i+1)%6]:
                add(-edge(x,y),-edge(y,z),t)
    for i in range(6):
        for x,y,z in it.product(B[i],B[(i+2)%6],B[(i+4)%6]):
            add(-T[x,y],-T[y,z],-edge(z,x))

    short = set()
    for b,d in it.combinations(blocks,2):
        for sub in it.combinations(b+d,10):
            for q in (sub,sub[::-1]):
                p = [q[h] for h in zig]
                ls = {edge(x,y) for x,y in zip(p,p[1:])}
                if 1 not in ls:
                    short.add(tuple(sorted(ls-{-1})))

    @lru_cache(None)
    def projections(i,k,used):
        return tuple(sorted({tuple(s[r] for r in used)
                             for s in it.combinations(blocks[i],k)}))
    for word in it.combinations_with_replacement(range(6),10):
        counts = tuple(word.count(i) for i in range(6))
        if len(set(word)) < 3 or any(k > len(b) for k,b in zip(counts,blocks)):
            continue
        labels = [(i,r) for i,k in enumerate(counts) for r in range(k)]
        for q in (labels,labels[::-1]):
            p = [q[h] for h in zig]
            cross = [(x,y) for x,y in zip(p,p[1:]) if x[0] != y[0]]
            if len(cross) > 4 or any(abs(x[0]-y[0]) == 3 for x,y in cross):
                continue
            used = sorted({v for xy in cross for v in xy})
            index = {v:j for j,v in enumerate(used)}
            pairs = [(index[x],index[y]) for x,y in cross]
            choices = [projections(i,k,tuple(r for h,r in used if h == i))
                       for i,k in enumerate(counts)]
            for take in it.product(*choices):
                vals = tuple(it.chain.from_iterable(take))
                short.add(tuple(sorted(edge(vals[j],vals[k]) for j,k in pairs)))
    clauses.extend(sorted(short,key=lambda q:(len(q),q)))

    # L fixes the first (left) vertex of a path in [i,j]; H fixes the right.
    L = H = {(i,j):1 for i in range(40) for j in range(i,40)}
    for k in range(2,11):
        A,D = {},{}
        for span in range(k-1,40):
            for i in range(40-span):
                j = i+span
                blue = edge(V[i],V[j])
                for M,prev,tail in ((A,(i,j-1),H[i+1,j]),(D,(i+1,j),L[i,j-1])):
                    old = M.get(prev,-1)
                    if old == 1 or (blue == -1 and tail == 1):
                        z = 1
                    elif blue == 1 or tail == -1:
                        z = old
                    elif old == -1 and blue == -1:
                        z = tail
                    elif old == -1 and tail == 1:
                        z = -blue
                    else:
                        z = -1 if k == 10 else var()
                        add(-old,z)
                        add(blue,-tail,z)
                    if k == 10:
                        add(-z)
                    M[i,j] = z
        L,H = A,D
    print("cut",cut,"unrestricted; vars,clauses,explicit path clauses:",
          n,len(clauses),len(short),flush=True)
    with Solver(name="cadical195",bootstrap_with=clauses) as solver:
        sat = solver.solve()
        print("cut",cut,"SAT" if sat else "UNSAT","conflicts",solver.accum_stats()["conflicts"],
              "seconds",round(time.monotonic()-start,2),flush=True)
        if sat:
            pos = set(v for v in solver.get_model() if v > 0)
            m = [[sum(1<<j for j,y in enumerate(B[(i+1)%6]) if edge(x,y) in pos)
                  for x in B[i]] for i in range(6)]
            z = certify(m,cut)
            print("cut,certificate,masks:",cut,z,m,flush=True)
            assert z == (0,0,0)

if __name__ == "__main__":
    ctx = mp.get_context("fork")
    for cut in (0,7):
        worker = ctx.Process(target=run,args=(cut,))
        worker.start()
        worker.join(138)
        if worker.is_alive():
            worker.terminate()
            worker.join()
            print("cut",cut,"UNKNOWN (time limit)",flush=True)
        elif worker.exitcode != 0:
            print("cut",cut,"worker error",worker.exitcode,flush=True)
```
