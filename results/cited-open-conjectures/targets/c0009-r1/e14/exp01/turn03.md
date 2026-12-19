```python
import time, random, bisect, multiprocessing as mp
from itertools import combinations
from functools import lru_cache
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver

def experiment():
    start = time.monotonic()
    rng = random.Random(124905)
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
        if s < 4:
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
    original_red = [v for v in range(1,len(seed)) if not seed[v]]
    top = len(edges)
    sat = Solver(name='cadical153')
    put = sat.add_clause
    def fresh():
        nonlocal top
        top += 1
        return top

    # Forbid a red alternating path, allowing either starting extreme.
    for m in range(2,13):
        L = [[0]*n for _ in range(n)]
        H = [[0]*n for _ in range(n)]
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

    def dp(R):
        low,high = [None,None,R],[None,None,R]
        for m in range(3,13):
            d,h = low[-1], high[-1]
            low.append(R*(h[::-1].cumsum(axis=0)[::-1]-h))
            high.append(R*(d.cumsum(axis=1)-d))
        return low,high

    def certify(model,limit):
        yes = {v for v in model if v>0}
        B = np.zeros_like(S)
        for v,e in enumerate(edges,1):
            B[e] = v in yes
        @lru_cache(None)
        def red(i,j,m,h):
            if j-i+1<m or B[i,j]:
                return 0
            if m==2:
                return 1
            if h:
                return sum(red(i,t,m-1,0) for t in range(i+m-2,j))
            return sum(red(t,j,m-1,1) for t in range(i+1,j-m+3))
        counts = tuple(sum(red(i,j,12,h) for i in range(n) for j in range(i+11,n))
                       for h in (0,1))
        B4 = np.linalg.matrix_power(B,4)
        counts += (int((B*B4).sum()),)
        added = [e for e in edges if B[e] and not S[e]]
        deleted = [e for e in edges if S[e] and not B[e]]
        assert len(added)<=limit and counts==(0,0,0)
        print("HIT K49: additions",added,"deletions",deleted,
              "independent (direct,reflected,C5)",counts,flush=True)

    # Shortcuts: sample per original blue edge, not globally, so rare
    # one-edge-away red paths are not crowded out by abundant ones.
    pure = set()
    cuts = 0
    R = U-S
    for v in [0]+[v for v in range(1,len(seed)) if seed[v]]:
        if v:
            R[edges[v-1]] = 1
        low,high = dp(R)
        cum = np.cumsum(np.concatenate((low[12].ravel(),high[12].ravel()))).tolist()
        total = cum[-1]
        if v==0:
            assert total==4 and int((S*np.linalg.matrix_power(S,4)).sum())==0
        if total>4 or not v:
            A = [None,None]+[x.tolist() for x in low[2:]]
            B = [None,None]+[x.tolist() for x in high[2:]]
            ranks = range(total) if total<=80 else rng.sample(range(total),80)
            for rank in ranks:
                pos = bisect.bisect_right(cum,rank)
                idx = rank-(cum[pos-1] if pos else 0)
                h,ij = divmod(pos,n*n)
                i,j = divmod(ij,n)
                cl = [E[i][j]]
                for m in range(12,2,-1):
                    for t in range(i+1,j):
                        ways = A[m-1][i][t] if h else B[m-1][t][j]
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
                assert len(set(cl))==11 and idx==0
                if not v:
                    pure.update(cl)
                if not v or v in cl:
                    put(cl)
                    cuts += 1
        if v:
            R[edges[v-1]] = 0

    # All one-missing cycles at the four seed witnesses; a bounded
    # reservoir per missing edge elsewhere. Full cycle constraints stay active.
    bins = {e:[] for e in original_red}
    seen = {e:0 for e in original_red}
    for a,b,c,d,e in combinations(range(n),5):
        cl = (E[a][b],E[b][c],E[c][d],E[d][e],E[a][e])
        if sum(seed[v] for v in cl)!=4:
            continue
        x = next(v for v in cl if not seed[v])
        k = seen[x] = seen[x]+1
        if x in pure or k<=80:
            bins[x].append(cl)
        else:
            t = rng.randrange(k)
            if t<80:
                bins[x][t] = cl
    for bucket in bins.values():
        for cl in bucket:
            put([-v for v in cl])
    print("shortcuts red/blue",cuts,sum(map(len,bins.values())),
          "setup seconds",round(time.monotonic()-start,2),flush=True)

    def totalizer(lits,cap):
        nonlocal top
        with ITotalizer(lits=lits,ubound=cap,top_id=top) as c:
            top = max(top,c.top_id)
            for cl in c.cnf.clauses:
                put(cl)
            return list(c.rhs)

    # Rebase the cost around proven cores. If every model sets at least
    # one variable in C true, count(C) = 1 + sum_{j=2..|C|} [count(C)>=j].
    # Each step preserves the minimum achievable cost for each edge coloring.
    soft = list(original_red)
    lb = 0
    while lb<16 and time.monotonic()-start<85:
        sat.conf_budget(9000)
        ok = sat.solve_limited(assumptions=[-v for v in soft])
        if ok is None:
            print("core mining conflict cap at",lb,flush=True)
            break
        if ok:
            certify(sat.get_model(),lb)
            return
        core = list(dict.fromkeys(-v for v in sat.get_core()))
        if not core:
            print("unbounded hard formula UNSAT",flush=True)
            return
        assert set(core)<=set(soft)
        original_size = len(core)
        # Trimming is optional: only a solver-confirmed UNSAT permits a shrink.
        for _ in range(3):
            rng.shuffle(core)
            sat.conf_budget(120)
            if sat.solve_limited(assumptions=[-v for v in core]) is not False:
                break
            nxt = list(dict.fromkeys(-v for v in sat.get_core()))
            assert set(nxt)<=set(core) and nxt
            if len(nxt)==len(core):
                break
            core=nxt
        put(core)
        C=set(core)
        soft=[v for v in soft if v not in C]
        if len(core)>1:
            soft.extend(totalizer(core,len(core)-1)[1:])
        lb+=1
        print("core bound",lb,"size",original_size,"->",len(core),
              "elapsed",round(time.monotonic()-start,2),flush=True)

    maximum=28
    rhs=totalizer(soft,maximum-lb)
    for k in range(max(12,lb),maximum+1):
        tick=time.monotonic()
        print("testing original-red addition cap",k,"residual cap",k-lb,flush=True)
        ans=sat.solve(assumptions=[-rhs[k-lb]])
        print("cap",k,"SAT" if ans else "UNSAT","seconds",round(time.monotonic()-tick,2),
              "cumulative conflicts",sat.accum_stats()["conflicts"],flush=True)
        if ans:
            certify(sat.get_model(),k)
            return
    sat.delete()

if __name__=="__main__":
    p=mp.get_context("fork").Process(target=experiment)
    p.start()
    p.join(282)
    if p.is_alive():
        p.terminate()
        p.join()
        print("time limit; no conclusion for the unfinished cap",flush=True)
    else:
        print("worker exit",p.exitcode,flush=True)
```
