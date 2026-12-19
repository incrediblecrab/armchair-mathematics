```python
from itertools import combinations
from threading import Timer
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def experiment(m, seconds):
    deadline = monotonic() + seconds
    mult = [1 if a in (0,3,6) else m for a in range(8)]
    n, ell = sum(mult), 2*m+2
    blue = [[(a-b)%8 not in (3,4,5) for b in range(8)] for a in range(8)]
    slack = 5*m*m+5*m+2 - (3*m+3)*(3*m+2)//2
    states = 1
    step = []
    for c in mult:
        step.append(states)
        states *= c+1
    idx = np.arange(states,dtype=np.int32)
    X = np.array([idx//d%(c+1) for c,d in zip(mult,step)],dtype=np.int16)
    Y = np.array(mult,dtype=np.int16)[:,None]-X
    p = X.sum(axis=0,dtype=np.int16)
    passcut = (X[6] <= X[0])  # reflection fixes the other multiplicities
    for A in range(1,256):
        z = np.zeros_like(p)
        for a in range(8):
            if A>>a&1: z += X[a]
        ids = np.flatnonzero(passcut & (z>m))
        score = np.zeros(len(ids),dtype=np.int16)
        for b in range(8):
            d = sum((X[a,ids] for a in range(8) if A>>a&1 and blue[a][b]),0)
            score += Y[b,ids]*np.maximum(0,d-m)
        passcut[ids[score>m*(z[ids]-m)]] = False

    # A red token moves inward by at most one position when its row or
    # column is peeled: shift the red prefix preceding the first blue.
    # At most 'slack' tokens are lost before reaching the central triangle.
    def red_edges(U):
        return sum(U[a]*U[b] for a,b in combinations(range(8),2) if not blue[a][b])
    def choose2(t):
        t = np.maximum(0,t)
        return t*(t-1)//2
    core = n-2*m
    preloss = np.maximum(0,red_edges(X)-choose2(np.minimum(core,p-m)))
    postloss = np.maximum(0,red_edges(Y)-choose2(np.minimum(core,n-p-m)))
    passcut &= preloss+postloss<=slack

    B = np.array(blue,dtype=np.int16)
    dl,dr = B@X,B@Y
    costs = np.zeros((8,states),dtype=np.int16)
    for a in range(8):
        rc = np.minimum(np.minimum(p,n-1-p),m)
        cc = np.minimum(np.minimum(p,n-p),m)
        rl = np.zeros_like(p)
        cl = np.zeros_like(p)
        for s in range(1,m+1):
            # For a row-s edge to survive s earlier column rounds, its
            # later endpoint needs >=s earlier blue neighbours before a.
            # Slots s,...,rc need distinct such endpoints. Column analogue:
            # col-s has survived s-1 earlier row rounds.
            ra = sum((Y[b]-(b==a))*(dl[b]>=s) for b in range(8) if blue[a][b])
            ca = sum(X[b]*(dr[b]-1>=s-1) for b in range(8) if blue[a][b])
            rl = np.maximum(rl,rc-s+1-ra)
            cl = np.maximum(cl,cc-s+1-ca)
        costs[a] = rl+cl

    levels = [np.flatnonzero(passcut & (p==t)) for t in range(n+1)]
    f,g = np.full(states,999,dtype=np.int16),np.full(states,999,dtype=np.int16)
    f[0],g[-1] = 0,0
    for ids in levels[:-1]:
        for a,dx in enumerate(step):
            u = ids[Y[a,ids]>0]
            v = u+dx
            f[v] = np.minimum(f[v],f[u]+costs[a,u])
    for ids in levels[-2::-1]:
        for a,dx in enumerate(step):
            u = ids[Y[a,ids]>0]
            v = u+dx
            g[u] = np.minimum(g[u],g[v]+costs[a,u])
    live = passcut & (f+g<=slack)
    print("m",m,"slack",slack,"minimum Hall slot loss",int(f[-1]),
          "admissible cuts",int(passcut.sum()),"corridor",int(live.sum()),flush=True)
    if not live[0]:
        print("EXCLUDED by prefix bounds",m,flush=True)
        return

    pool = IDPool()
    solver = Solver(name='cadical195')
    new = pool.id
    add = solver.add_clause
    def one(S):
        add(S)
        if len(S)<=9:
            for a,b in combinations(S,2): add([-a,-b])
        else:
            for c in CardEnc.atmost(S,1,vpool=pool,encoding=EncType.seqcounter).clauses:
                add(c)

    w = [[new() for a in range(8)] for i in range(n)]
    for row in w: one(row)
    statesat = {u:new() for u in np.flatnonzero(live)}
    for t,ids in enumerate(levels):
        ids = ids[live[ids]]
        one([statesat[u] for u in ids])
        if t==n: break
        for u in ids:
            for a,dx in enumerate(step):
                v = u+dx
                c = [-statesat[u],-w[t][a]]
                if Y[a,u]>0 and live[v] and f[u]+costs[a,u]+g[v]<=slack:
                    c.append(statesat[v])
                add(c)
    edge = {}
    for i,j in combinations(range(n),2):
        e = edge[i,j] = new()
        for a in range(8):
            add([-w[i][a],-e]+[w[j][b] for b in range(8) if blue[a][b]])
            add([-w[i][a],e]+[w[j][b] for b in range(8) if not blue[a][b]])
            add([-w[j][a],-e]+[w[i][b] for b in range(8) if blue[a][b]])
            add([-w[j][a],e]+[w[i][b] for b in range(8) if not blue[a][b]])

    # Exact peeling network. In each scan OR carries the occupied-slot
    # flag, AND keeps the edge iff a previous edge in that scan was blue.
    current = edge.copy()
    slots = []
    lo,hi = 0,n-1
    for t in range(2*m):
        nxt = {}
        if t%2==0:
            scans = [[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
            lo+=1
        else:
            scans = [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)]
            hi-=1
        for scan in scans:
            carry = current[scan[0]]
            for ij in scan[1:]:
                v = current[ij]
                up,down = new(),new()
                add([-carry,up]); add([-v,up]); add([carry,v,-up])
                add([carry,-down]); add([v,-down]); add([-carry,-v,down])
                nxt[ij] = down
                carry = up
            slots.append(carry)
        current=nxt
    for v in current.values(): add([-v])
    for c in CardEnc.atmost([-v for v in slots],slack,vpool=pool,
                            encoding=EncType.seqcounter).clauses:
        add(c)

    # Exact outward path automaton, without the extra survival requirement
    # of peeling. The initial edge starts on the left. To extend, seek a
    # smaller row in the same column, then a larger column in the same row.
    prev = None
    lo,hi=0,n-1
    for t in range(2*m):
        nxt = {}
        if t%2==0:
            scans = [[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
            lo+=1
        else:
            scans = [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)]
            hi-=1
        for scan in scans:
            carry = None
            for ij in scan[:-1]:
                v = new()
                if carry is not None: add([-carry,v])
                c = [-edge[ij],v]
                if prev is not None: c.append(-prev[ij])
                add(c)
                i,j=ij
                nxt[(i+1,j) if t%2==0 else (i,j-1)] = v
                carry=v
        prev=nxt
    for ij,v in prev.items(): add([-v,-edge[ij]])

    print("m",m,"CNF variables/clauses",pool.top,solver.nof_clauses(),flush=True)
    timer = Timer(max(0.1,deadline-monotonic()),solver.interrupt)
    timer.start()
    try:
        ok=solver.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
    print("m",m,"EXCLUDED" if ok is False else "TIME LIMIT" if ok is None else "SAT",
          solver.accum_stats(),flush=True)
    if ok:
        model=set(solver.get_model())
        word=[next(a for a in range(8) if row[a] in model) for row in w]
        L,R={},{}
        for gap in range(1,n):
            for i in range(n-gap):
                j=i+gap
                if blue[word[i]][word[j]]:
                    L[i,j]=1+max([1]+[R.get((h,j),0) for h in range(i+1,j)])
                    R[i,j]=1+max([1]+[L.get((i,h),0) for h in range(i+1,j)])
        d=max(L.values())
        tri=sum(not any(blue[word[i]][word[j]] for i,j in combinations(t,2))
                for t in combinations(range(n),3))
        print("word",''.join(map(str,word)),"maximum left-starting",d,"triangles",tri,flush=True)
        assert not tri and d<ell
    solver.delete()
    return ok

if experiment(6,250) is False:
    experiment(7,28)
```
