```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

def vs(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def inspect(a, rooted):
    n = len(a)
    F = (1 << n)-1
    t = [sum(1 << x for x in range(n) if a[x] >> y & 1) for y in range(n)]
    deg = [(i.bit_count(),o.bit_count()) for i,o in zip(t,a)]
    assert min(min(d) for d in deg) >= 3
    assert [v for v,d in enumerate(deg) if d == (3,3)] == ([0] if rooted else [])
    assert not any(row & (~F | (1 << x)) for x,row in enumerate(a))
    ds = [(S,F ^ sum(1 << i for i in S))
          for k in range(3) for S in combinations(range(n),k)]
    def reach(rows,x,K):
        seen = f = 1 << x
        while f:
            u = 0
            for v in vs(f):
                u |= rows[v]
            f = u & K & ~seen
            seen |= f
        return seen
    for S,K in ds:
        x = (K & -K).bit_length()-1
        assert reach(a,x,K) == reach(t,x,K) == K
    heavy,bad,wit = 0,[],{}
    for x,row in enumerate(a):
        for y in vs(row):
            h = deg[x][1]>3 and deg[y][0]>3
            heavy += h
            if rooted and not h:
                continue
            g = a.copy()
            g[x] ^= 1 << y
            for S,K in ds:
                if x not in S and y not in S and not (rooted and 0 in S):
                    if not reach(g,x,K) >> y & 1:
                        wit[x,y] = S
                        break
            else:
                bad.append((x,y))
    return heavy,bad,wit,deg,len(ds)

def extend(a):
    # Insert two three-vertex cliques between root 0 and its old neighbors.
    n = len(a)
    A,B = list(range(n,n+3)),list(range(n+3,n+6))
    P = [x for x in range(1,n) if a[x]&1]
    Q = list(vs(a[0]))
    assert len(P) == len(Q) == 3
    g = [row & ~1 for row in a]+[0]*6
    g[0] = sum(1 << b for b in B)
    for i,(u,v) in enumerate(zip(A,B)):
        g[u] = 1 | (1 << Q[i]) | sum(1 << w for w in A if w!=u)
        g[v] = (1 << u) | sum(1 << w for w in B if w!=v)
        g[P[i]] |= 1 << v
    return g

def splice(a):
    b = len(a)-1
    g = [0]*(2*b)
    for x,row in enumerate(a):
        for y in vs(row):
            if x == 0:
                g[b+y-1] |= 1 << (y-1)
            elif y == 0:
                g[x-1] |= 1 << (b+x-1)
            else:
                g[x-1] |= 1 << (y-1)
                g[b+y-1] |= 1 << (b+x-1)
    return g

def describe(a):
    h,bad,wit,deg,checks = inspect(a,True)
    g = splice(a)
    h2,bad2,wit2,deg2,checks2 = inspect(g,False)
    print("H",a,"intact checks",checks,"root-avoiding deficit/heavy",(len(bad),h),
          "unblocked",bad,"splice order/arcs/checks/critical",
          (len(g),sum(map(int.bit_count,g)),checks2,len(wit2)),
          "removable",bad2,flush=True)
    if not bad2:
        print("Splice adjacency",list(map(lambda row:list(vs(row)),g)))
        print("Degree pairs (in,out)",deg2)
        print("Every deletion in size-then-lexicographic order:", "1"*checks2)
        print("Removed arc = failed ordered pair; blockers:",wit2,flush=True)
    return len(bad),len(bad2)

# A reproducible cap with a terminal matching. Its extension has 12 nonroots.
base = [0]*7
base[0] = sum(1 << j for j in (4,5,6))
for i in (1,2,3):
    j = i+3
    base[i] = 1 | (1 << j) | sum(1 << k for k in (1,2,3) if k!=i)
    base[j] = (1 << i) | sum(1 << k for k in (4,5,6) if k!=j)
print("Terminal-matching control, before and after extension:")
describe(base)
describe(extend(base))

# Search unrestricted terminal caps with b=5..9; each successful cap extends
# to exactly b+6 nonroots. An exception is a heavy arc allowed to lack a cut.
# Enumerating every two-vertex separator permits sharing a sole-crossing
# indicator across all heavy arcs, rather than choosing a partition per arc.
def capsearch(b,t,limit,seconds):
    n = b+1
    V = range(n)
    P = {1,2,3}
    Q = set(range(1,1+t)) | set(range(4,7-t))
    assert max(Q)<=b
    F = (1 << n)-1
    pool = IDPool()
    var = pool.id
    A = {(i,j):var() for i in range(1,n) for j in range(1,n) if i!=j}
    ho = [None]+[var() for _ in range(b)]
    hi = [None]+[var() for _ in range(b)]
    ex = {e:var() for e in A}
    cert = {e:[] for e in A}
    cnf = []
    add = cnf.append
    def card(lits,bound,lower=False,guard=()):
        enc = CardEnc.atleast if lower else CardEnc.atmost
        for clause in enc(lits=lits,bound=bound,vpool=pool).clauses:
            add(list(guard)+clause)
    for i in range(1,n):
        for hv,lits,d in (
            (ho[i],[A[i,j] for j in range(1,n) if j!=i],int(i in P)),
            (hi[i],[A[j,i] for j in range(1,n) if j!=i],int(i in Q))):
            card(lits+[-hv],4-d,True)
            card(lits,3-d,guard=[hv])
        add([hi[i],ho[i]])
    card(list(ex.values()),limit)
    for (x,y),z in ex.items():
        add([-z,A[x,y]])
        add([-z,ho[x]])
        add([-z,hi[y]])
    # Lexicographic transpositions inside each of the four port classes.
    for i in range(1,b):
        j=i+1
        if (i in P,i in Q)!=(j in P,j in Q):
            continue
        perm = list(V)
        perm[i],perm[j] = j,i
        pairs = [(ho[i],ho[j]),(hi[i],hi[j])]
        pairs += [(v,A[perm[x],perm[y]]) for (x,y),v in A.items()]
        used,pre = set(),[]
        for u,v in pairs:
            key = min(u,v),max(u,v)
            if u==v or key in used:
                continue
            used.add(key)
            add(pre+[u,-v])
            p=var()
            add(pre+[u,v,p])
            add(pre+[-u,-v,p])
            pre=[-p]
    for s1,s2 in combinations(V,2):
        K=F^(1<<s1)^(1<<s2)
        L=(K-1)&K
        while L:
            R=K^L
            left=list(vs(L))
            right=list(vs(R))
            # If any fixed root arc crosses, connectivity holds and no
            # internal arc can be this partition's sole crossing.
            fixed=((L&1 and any(j in Q for j in right)) or
                   (R&1 and any(i in P for i in left)))
            if not fixed and len(left)>=2 and len(right)>=2:
                es=[(i,j) for i in left if i for j in right if j]
                lits=[A[e] for e in es]
                add(lits)
                if s1!=0 and s2!=0:
                    z=var()
                    card(lits,1,guard=[-z])
                    for e in es:
                        cert[e].append(z)
            L=(L-1)&K
    for (x,y),z in A.items():
        add([-z,-ho[x],-hi[y],ex[x,y]]+cert[x,y])
    with Minisat22(bootstrap_with=cnf) as solver:
        clock=Timer(seconds,solver.interrupt)
        clock.start()
        try:
            ans=solver.solve_limited(expect_interrupt=True)
            conf=solver.accum_stats()["conflicts"]
            if ans is not True:
                return "UNSAT" if ans is False else "budget",conf,None
            model=set(solver.get_model())
        finally:
            clock.cancel()
            clock.join()
    a=[sum(1 << y for y in Q)]
    for x in range(1,n):
        a.append(int(x in P) | sum(1 << y for y in range(1,n)
                                   if y!=x and A[x,y] in model))
    assert len(inspect(a,True)[1])<=limit
    return "SAT",conf,a

start=monotonic()
best=(3,6)
for b in range(5,10):
    for t in range(max(0,6-b),4):
        if monotonic()-start>235:
            print("global budget reached",flush=True)
            raise SystemExit
        status,conf,a=capsearch(b,t,2,8)
        print("terminal b,overlap", (b,t), "at most two unblocked:", status,
              "conflicts",conf,flush=True)
        if a is not None:
            print("Unextended cap",a,"unblocked",inspect(a,True)[1])
            result=describe(extend(a))
            best=min(best,result)
            if result[1]==0:
                raise SystemExit
            if result[0]>0:
                status,conf,a=capsearch(b,t,result[0]-1,4)
                print("smaller deficit terminal search:",status,conf,flush=True)
                if a is not None:
                    result=describe(extend(a))
                    best=min(best,result)
                    if result[1]==0:
                        raise SystemExit
print("Smallest observed (rooted deficit, splice removables):", best)
```
