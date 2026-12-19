```python
import bisect
import multiprocessing as mp
import random
import time
from collections import Counter
from functools import lru_cache
from itertools import combinations
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

def run():
    start = time.monotonic()
    rng = random.Random(12490504)
    blocks = [
        [512,928,1023,512,1023,512,1023,1023,1023],
        [1<<i for i in range(10)],
        [0,3,11,131,15,31,191,511,95,511,1023],
        [0,3,31,95]+[511]*6,
        [511,511,0,511,511,0,511,95,0],
    ]
    off = np.cumsum([0]+list(map(len,blocks))).tolist()
    n = off[-1]
    U = np.triu(np.ones((n,n),dtype=np.int64),1)
    S = U.copy()
    P = None
    for s,A in enumerate(blocks):
        S[off[s]:off[s+1],off[s]:off[s+1]] = 0
        if s<4:
            M = np.array([[(x&y)==(y if s==0 else x) for y in blocks[s+1]]
                          for x in A],dtype=np.int64)
            S[off[s]:off[s+1],off[s+1]:off[s+2]] = M
            P = M if P is None else P@M
    S[:off[1],off[4]:] = P==0
    edges = list(combinations(range(n),2))
    E = [[0]*n for _ in range(n)]
    for v,(i,j) in enumerate(edges,1):
        E[i][j] = v
    seed = [False]+[bool(S[e]) for e in edges]
    red = [v for v in range(1,len(seed)) if not seed[v]]
    blue = [v for v in range(1,len(seed)) if seed[v]]
    sat = Solver(name='g4')
    put = sat.add_clause
    top = len(edges)
    def fresh():
        nonlocal top
        top += 1
        return top

    for m in range(2,13):
        L,H = ([[0]*n for _ in range(n)] for _ in range(2))
        for i in range(n):
            for j in range(i+m-1,n):
                x = E[i][j]
                if m==12:
                    put([x,-prevH[i+1][j]])
                    put([x,-prevL[i][j-1]])
                else:
                    l,h = fresh(),fresh()
                    L[i][j],H[i][j] = l,h
                    put([x,l] if m==2 else [x,-prevH[i+1][j],l])
                    put([x,h] if m==2 else [x,-prevL[i][j-1],h])
        if m<12:
            for i in range(n):
                for j in range(i+m,n):
                    put([-L[i][j-1],L[i][j]])
                    put([-H[i+1][j],H[i][j]])
            prevL,prevH = L,H
    T = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+2,n):
            T[i][j] = fresh()
            for v in range(i+1,j):
                put([-E[i][v],-E[v][j],T[i][j]])
    for i in range(n):
        for j in range(i+4,n):
            for v in range(i+2,j-1):
                put([-T[i][v],-T[v][j],-E[i][j]])

    # Seven overlapping cost counters: left two blocks, right two blocks,
    # everything else, and their unions. Every seed-red edge is eligible.
    cap = 24
    group = {v:1 if edges[v-1][1]<off[2] else
               2 if edges[v-1][0]>=off[3] else 4 for v in red}
    groups = range(1,8)
    gm = {g:sum(1<<v for v in red if group[v]&g) for g in groups}
    rhs = {}
    for g in (1,2,4):
        with ITotalizer(lits=[v for v in red if group[v]==g],
                        ubound=cap,top_id=top) as c:
            top = c.top_id
            for cl in c.cnf.clauses:
                put(cl)
            rhs[g] = [0]+list(c.rhs)
    for g in (3,5,6,7):
        rhs[g] = [0]+[fresh() for _ in range(cap+1)]
        for a in range(1,g):
            b = g^a
            if (a&g)!=a or a>=b:
                continue
            for s in range(cap+2):
                for t in range(int(s==0),cap+2-s):
                    put(([-rhs[a][s]] if s else [])+
                        ([-rhs[b][t]] if t else [])+[rhs[g][s+t]])
    for g in groups:
        for i in range(2,cap+2):
            put([-rhs[g][i],rhs[g][i-1]])

    def dp(R):
        A,D = [None,None,R],[None,None,R]
        for m in range(3,13):
            l,h = A[-1],D[-1]
            A.append(R*(h[::-1].cumsum(axis=0)[::-1]-h))
            D.append(R*(l.cumsum(axis=1)-l))
        return A,D

    R = U-S
    pure = set()
    pack = {}
    one_red_clauses = 0
    for f in [0]+blue:
        if f:
            R[edges[f-1]] = 1
        A,D = dp(R)
        cum = np.cumsum(np.concatenate((A[12].ravel(),D[12].ravel()))).tolist()
        total = cum[-1]
        if not f:
            assert (int(A[12].sum()),int(D[12].sum()),
                    int((S*np.linalg.matrix_power(S,4)).sum()))==(2,2,0)
        masks = set(pure)
        if not f or total>4:
            A = [None,None]+[x.tolist() for x in A[2:]]
            D = [None,None]+[x.tolist() for x in D[2:]]
            for rank in (range(total) if total<=350 else rng.sample(range(total),350)):
                pos = bisect.bisect_right(cum,rank)
                idx = rank-(cum[pos-1] if pos else 0)
                h,ij = divmod(pos,n*n)
                i,j = divmod(ij,n)
                cl = [E[i][j]]
                for m in range(12,2,-1):
                    for t in range(i+1,j):
                        ways = A[m-1][i][t] if h else D[m-1][t][j]
                        if idx<ways:
                            break
                        idx -= ways
                    else:
                        raise AssertionError("unranking")
                    if h:
                        j=t
                    else:
                        i=t
                    h=1-h
                    cl.append(E[i][j])
                mask = sum(1<<v for v in cl if not seed[v])
                if mask not in masks:
                    put(cl)
                    one_red_clauses += 1
                    masks.add(mask)
        if not f:
            pure = masks.copy()
            assert len(pure)==4
        info = {}
        for g in groups:
            local = sorted(m for m in masks if not m & ~gm[g])
            best,intersection = 0,0
            for trial in range(15 if len(local)>5 else 2):
                if trial:
                    rng.shuffle(local)
                used = k = 0
                for m in local:
                    if not m&used:
                        k += 1
                        used |= m
                if k>best:
                    best,intersection = k,used
                elif k==best:
                    intersection &= used
            info[g] = best,intersection
            if best:
                put(([f] if f else [])+[rhs[g][best]])
        pack[f] = info
        if f:
            R[edges[f-1]] = 0

    # Adding e and deleting f costs at least the size of a disjoint
    # local packing, plus e itself if one maximum packing avoids it.
    need = {v:[0]*8 for v in red}
    near = 0
    for a,b,c,d,e in combinations(range(n),5):
        cl = (E[a][b],E[b][c],E[c][d],E[d][e],E[a][e])
        if sum(seed[v] for v in cl)!=4:
            continue
        put([-v for v in cl])
        x = next(v for v in cl if not seed[v])
        xx = 1<<x
        original = [pack[f] for f in cl if f!=x]
        for g in groups:
            extra = bool(group[x]&g)
            lower = min(f[g][0]+int(extra and not (xx&f[g][1])) for f in original)
            need[x][g] = max(need[x][g],lower)
        near += 1
    for x,lb in need.items():
        for g in groups:
            if lb[g]:
                put([-x,rhs[g][lb[g]]])

    # Exact structural shortcut: six predecessors of u and six successors
    # of w form a red K6,6 if joined by blue walks of total length four.
    # Such an ordered rectangle contains the alternating P12.
    def six(lits):
        nonlocal top
        if len(lits)<6:
            return 0
        with ITotalizer(lits=lits,ubound=5,top_id=top) as c:
            top = c.top_id
            for cl in c.cnf.clauses:
                put(cl)
            return c.rhs[5]
    inc,out = {},{}
    for v in range(n):
        for r,M in [(1,E),(2,T)]:
            inc[v,r] = six([M[i][v] for i in range(v) if M[i][v]])
            out[v,r] = six([M[v][j] for j in range(v+1,n) if M[v][j]])
        if inc[v,2] and out[v,2]:
            put([-inc[v,2],-out[v,2]])
    for i,j in edges:
        for r,s,M in [(1,1,T),(1,2,E),(2,1,E)]:
            if M[i][j] and inc[i,r] and out[j,s]:
                put([-inc[i,r],-M[i][j],-out[j,s]])

    print("sampled distinct red clauses",one_red_clauses,"near cycles",near,
          "cost group sizes",sorted(Counter(group.values()).items()),
          "global lower bounds for adding a seed-red edge",
          sorted(Counter(v[7] for v in need.values()).items()),
          "setup seconds",round(time.monotonic()-start,2),flush=True)

    def verify(model,k):
        model = {v for v in model if v>0}
        B = np.zeros_like(S)
        for v,e in enumerate(edges,1):
            B[e] = v in model
        @lru_cache(None)
        def paths(i,j,m,h):
            if j-i+1<m or B[i,j]:
                return 0
            if m==2:
                return 1
            if h:
                return sum(paths(i,t,m-1,0) for t in range(i+1,j))
            return sum(paths(t,j,m-1,1) for t in range(i+1,j))
        cert = tuple(sum(paths(i,j,12,h) for i,j in edges) for h in (0,1))
        cert += (int((B*np.linalg.matrix_power(B,4)).sum()),)
        added = [e for e in edges if B[e] and not S[e]]
        deleted = [e for e in edges if S[e] and not B[e]]
        assert cert==(0,0,0) and len(added)<=k
        print("K49 HIT: add",added,"delete",deleted,"certificate",cert,flush=True)

    # The low budgets warm up the incremental solver; only original-red
    # additions are capped, never original-blue deletions.
    for k in [6,9,11]+list(range(12,cap+1)):
        sat.set_phases([v if seed[v] else -v for v in range(1,len(seed))])
        tick = time.monotonic()
        print("testing cap",k,flush=True)
        ans = sat.solve(assumptions=[-rhs[7][k+1]])
        print("cap",k,"SAT" if ans else "UNSAT","seconds",round(time.monotonic()-tick,2),
              "cumulative conflicts",sat.accum_stats()["conflicts"],flush=True)
        if ans:
            verify(sat.get_model(),k)
            break
    sat.delete()

if __name__=="__main__":
    p = mp.get_context("fork").Process(target=run)
    p.start()
    p.join(283)
    if p.is_alive():
        p.terminate()
        p.join()
        print("time limit; last unfinished cap unresolved",flush=True)
    else:
        print("worker exit",p.exitcode,flush=True)
```
