```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Cadical195

# Search uniform inflations of near-threshold consecutive-clique templates.
# A doubled template containing a red path on 2m vertices (m odd) forces
# a red path on at least tm-(t%2) vertices in every inflation t >= 2.
# For t=2q, stretch each matched pair to q pairs. For t=2q+1, give one
# extra pair to every second matched pair, excluding the innermost pair.
# Two occurrences of one base vertex on the same side are consecutive;
# occurrences on opposite sides must form the innermost pair. Thus this
# construction never uses more than t copies of any base vertex.

def deficits(d, b):
    if b == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for tail in deficits(d-i, b-1):
                yield (i,)+tail

def get_sizes(m, b, n):
    d = b*(m-1)-n
    if d < 0:
        return []
    return sorted((tuple(m-1-i for i in ds) for ds in deficits(d, b)
                   if ds <= ds[::-1] and max(ds) < m-1),
                  key=lambda s: (max(s)-min(s),s))

def verify(sizes, mats, t, a):
    b = len(sizes)
    reach = mats[0][:]
    for mat in mats[1:]:
        nr = []
        for mask in reach:
            v = 0
            for j, r in enumerate(mat):
                if mask >> j & 1:
                    v |= r
            nr.append(v)
        reach = nr
    close = [((1 << sizes[-1])-1) ^ r for r in reach]
    vertices = [(u,i) for u,size in enumerate(sizes) for i in range(size)
                for _ in range(t)]
    n = len(vertices)
    blue = [[False]*n for _ in range(n)]
    for i,j in combinations(range(n), 2):
        u,r = vertices[i]
        v,s = vertices[j]
        if u == v:
            continue
        row = mats[u][r] if v==u+1 else close[r] if (u,v)==(0,b-1) else -1
        blue[i][j] = blue[j][i] = bool(row >> s & 1)
    cols = [[0,1]+[0]*(n-1) for _ in range(n)]
    F,G = [0]*(n+1),[0]*(n+1)
    for i in reversed(range(n)):
        row = [0,1]+[0]*(n-1)
        for j in range(i+1,n):
            if not blue[i][j]:
                for k in range(j-i+1,1,-1):
                    f,g = cols[j][k-1],row[k-1]
                    row[k] += f
                    cols[j][k] += g
                    F[k] += f
                    G[k] += g
    L = max(k for k in range(2,n+1) if F[k]+G[k])
    cycles = 0
    for i in range(n):
        p = [int(j==i) for j in range(n)]
        for _ in range(b-1):
            p = [sum(p[k] for k in range(i,j) if blue[k][j]) for j in range(n)]
        cycles += sum(c for j,c in enumerate(p) if blue[i][j])
    assert L < a and 2*n+1 >= (2*b-1)*L and F[a]==G[a]==cycles==0
    return dict(base_sizes=sizes, t=t, adjacent_blue_row_masks=mats,
                closing_blue_row_masks=close, a=a,b=b,N=n,L=L,
                red_counts_at_L=(F[L],G[L]), red_counts_at_a=(F[a],G[a]),
                blue_cycles=cycles)

def test(sizes,t,a,budget):
    b,n0 = len(sizes),sum(sizes)
    B = [list(range(sum(sizes[:i]),sum(sizes[:i+1]))) for i in range(b)]
    with Cadical195() as sol:
        nv = 1
        sol.add_clause([1])
        def new():
            nonlocal nv
            nv += 1
            return nv
        e = [[1]*n0 for _ in range(n0)]
        for u,v in combinations(range(b),2):
            for x in B[u]:
                for y in B[v]:
                    e[x][y] = -new() if v==u+1 or (u,v)==(0,b-1) else -1
        for x in B[0]:
            path = [-e[x][y] for y in B[1]]
            for u in range(1,b-1):
                nr = []
                for z in B[u+1]:
                    r = new() if u < b-2 else e[x][z]
                    for y,old in zip(B[u],path):
                        sol.add_clause([-old,e[y][z],r])
                    nr.append(r)
                path = nr

        # Threshold DP. A cached gate is a one-sided lower bound on
        # old OR (edge AND other); exact threshold values always extend a model.
        cache = {}
        def step(old,edge,other,forbid):
            if edge==-1 or other==-1:
                return old
            if forbid:
                sol.add_clause([-x for x in (edge,other) if x!=1])
                return -1
            if old==1 or old==edge or old==other:
                return old
            if edge==1 or other==1 or edge==other:
                term = other if edge==1 else edge
                if term==1 or old==-1:
                    return term
                key = (min(old,term),max(old,term))
                z = cache.get(key)
                if z is None:
                    z = cache[key] = new()
                    sol.add_clause([-old,z])
                    sol.add_clause([-term,z])
                return z
            key = (old,min(edge,other),max(edge,other))
            z = cache.get(key)
            if z is None:
                z = cache[key] = new()
                if old!=-1:
                    sol.add_clause([-old,z])
                sol.add_clause([-edge,-other,z])
            return z

        def bound(scale,A):
            n = n0*scale
            idx = [i//scale for i in range(n)]
            diag = [1,1]+[-1]*(A-1)
            cols = [diag]*n
            for i in reversed(range(n)):
                row = diag
                erow = e[idx[i]]
                for j in range(i+1,n):
                    edge = erow[idx[j]]
                    if edge==-1:
                        continue
                    prev,col = row,cols[j]
                    row,nxt = prev[:],col[:]
                    for k in range(2,min(A,j-i+1)+1):
                        row[k] = step(prev[k],edge,col[k-1],k==A)
                        nxt[k] = step(col[k],edge,prev[k-1],k==A)
                    cols[j] = nxt
        if t>1:
            # Stretching the disjoint pairs of a base path is already sufficient
            # to rule out some base colorings without inspecting all clones.
            A0 = next(k for k in range(2,n0+1) if t*(k-k%2)+k%2 >= a)
            bound(1,A0)
        bound(t,a)
        cache.clear()
        sol.conf_budget(budget)
        ok = sol.solve_limited()
        if ok is not True:
            return ("UNSAT" if ok is False else "UNKNOWN"),None
        pos = set(sol.get_model())
        mats = [[sum(int(-e[x][y] in pos)<<j for j,y in enumerate(B[u+1]))
                 for x in B[u]] for u in range(b-1)]
        return "SAT",verify(sizes,mats,t,a)

def cases(m,b):
    k = 2*b-1
    n0 = (k*m-3)//2
    # Sizes >= m already force L_t >= tm at every scale. The other
    # partitions are enumerated up to reversal. 2*N+1 = k*t*m-3*t+1.
    # After the doubled test, odd t with 3*t>2*b cannot be counterexamples.
    ts = (2,)+tuple(range(1,2*b//3+1,2))
    return n0,ts,get_sizes(m,b,n0)

def run():
    start = monotonic()
    order = [(5,3),(7,3),(5,4),(7,4),(7,5),(9,5),(9,6),(11,7),
             (9,3),(9,4),(11,5),(11,6),(11,3),(11,4),(13,6),
             (13,7),(13,5),(13,4),(13,3),(15,7),(15,6),(15,5)]
    pending = []
    complete = []
    for m,b in order:
        n0,ts,ss = cases(m,b)
        tally = Counter()
        for s in ss:
            for t in ts:
                if monotonic()-start > 235:
                    print("interrupted family",m,b,"partial:",dict(tally),flush=True)
                    print("complete all-scale families (m,b):",complete,flush=True)
                    return
                a = (2*t*n0+1)//(2*b-1)+1
                status,cert = test(s,t,a,9000)
                tally[t,status] += 1
                if cert:
                    print("COUNTEREXAMPLE:",cert,flush=True)
                    return
                if status=="UNKNOWN":
                    pending.append((m,b,n0,s,t,a))
        if all(tally[t,"UNSAT"]==len(ss) for t in ts):
            complete.append((m,b))
        print("m,b,base N, partition orbits, finite-scale checks, seconds:",
              m,b,n0,len(ss),dict(tally),round(monotonic()-start,1),flush=True)
    print("complete all-scale families (m,b):",complete,flush=True)
    retry = Counter()
    for m,b,n0,s,t,a in pending:
        if monotonic()-start > 235:
            break
        status,cert = test(s,t,a,60000)
        retry[m,b,status] += 1
        if cert:
            print("COUNTEREXAMPLE:",cert,flush=True)
            return
    print("higher-budget rechecks:",dict(retry),flush=True)

run()
```
