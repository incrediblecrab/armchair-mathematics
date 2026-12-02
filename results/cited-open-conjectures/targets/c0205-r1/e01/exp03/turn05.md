```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from threading import Timer
from time import monotonic
import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Exhaust the zero-optimum target up to relabeling, rather than sampling more
# matchings. Fix an optimal matching as the identity. X is low-out, Y low-in;
# they are disjoint, and the remaining z vertices are high on both shores.
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def shapes(a,b,t,q):
    # A size-t matching can be pinned; enumerate every choice of extra edges.
    # Canonicalize the resulting UNMARKED interface under S_a x S_b.
    pinned = tuple((i,i) for i in range(t))
    others = [(i,j) for i in range(a) for j in range(b) if (i,j) not in pinned]
    seen = set()
    for extra in combinations(others,q-t):
        E = pinned+extra
        active = sorted({i for i,j in E})
        key = None
        for perm in permutations(range(len(active))):
            p = dict(zip(active,perm))
            cols = [0]*b
            for i,j in E:
                cols[j] |= 1<<p[i]
            k = tuple(sorted(cols))
            if key is None or k<key:
                key = k
        if key not in seen:
            seen.add(key)
            yield E

@lru_cache(None)
def partitions(n):
    f = (1<<n)-1
    out = []
    for p,s in combinations(range(n),2):
        deleted = (1<<p)|(1<<s)
        rem = f^deleted
        A = (rem-1)&rem
        while A:
            out.append((A,rem^A,deleted))
            A = (A-1)&rem
    return out

def audit(raw):
    n = len(raw)
    f = (1<<n)-1
    def hall(rows):
        nb = [0]*(1<<n)
        for u in range(1,1<<n):
            b = u & -u
            nb[u] = nb[u^b] | rows[b.bit_length()-1]
            if nb[u].bit_count()<min(n,u.bit_count()+3):
                return False
        return True
    assert hall(raw)
    dc = [sum(r>>j&1 for r in raw) for j in range(n)]
    cost = np.full((n,n),n+1,dtype=int)
    forced = []
    for i,r in enumerate(raw):
        for j in bits(r):
            cost[i,j] = int(r.bit_count()==dc[j]==4)
            test = raw.copy()
            test[i] ^= 1<<j
            if hall(test):
                assert i==j
                forced.append(i)
    for i in forced:
        c = cost[i,i]
        cost[i,:] = cost[:,i] = n+1
        cost[i,i] = c
    ii,m = linear_sum_assignment(cost)
    assert sum(cost[ii,m])==0
    adj = [sum(1<<j for j in range(n) if i!=j and r>>m[j]&1)
           for i,r in enumerate(raw)]
    deg = [(r.bit_count(),sum(a>>i&1 for a in adj)) for i,r in enumerate(adj)]
    assert (3,3) not in deg
    def reach(u,s,v=-1):
        seen = work = 1<<u
        while work:
            b = work & -work
            i = b.bit_length()-1
            r = adj[i] if i!=u or v<0 else adj[i] & ~(1<<v)
            add = r & ~(s|seen)
            work = (work^b)|add
            seen |= add
        return seen
    cuts = [sum(1<<i for i in S) for d in range(3) for S in combinations(range(n),d)]
    for s in cuts:
        assert all(reach(u,s)==f^s for u in bits(f^s))
    witnesses = []
    for u,r in enumerate(adj):
        for v in bits(r):
            for s in cuts:
                if s & ((1<<u)|(1<<v)):
                    continue
                A = reach(u,s,v)
                if not A>>v&1:
                    witnesses.append((u,v,s,A))
                    break
            else:
                raise AssertionError(("redundant",u,v))
    print("ZERO: B rows, forced diagonals, matching",raw,forced,list(map(int,m)),
          "out masks",adj,"(out,in)",deg,"strong deletion sets",len(cuts),flush=True)
    print("per arc (u,v,deleted mask,reachable mask)",witnesses,flush=True)

def build(n,a,b,E):
    f = (1<<n)-1
    X = (1<<a)-1
    Y = ((1<<b)-1)<<a
    Z = f^(X|Y)
    R,C = f^X,f^Y
    z,q = Z.bit_count(),len(E)
    pool = IDPool()
    edge = {(i,j):pool.id(('arc',i,j)) for i in range(n) for j in range(n) if i!=j}
    es = {(i,a+j) for i,j in E}
    pin = [sum(1<<j for u,j in es if u==i) for i in range(n)]
    allow = [(f^(1<<i)) & (~Y|pin[i]) if X>>i&1 else f^(1<<i) for i in range(n)]
    col = [sum(1<<i for i in range(n) if allow[i]>>j&1) for j in range(n)]
    needL = [3+int(not (X>>i&1)) for i in range(n)]
    needR = [3+int(not (Y>>j&1)) for j in range(n)]
    F = []
    for i in bits(X):
        for j in bits(Y):
            F.append([edge[i,j] if (i,j) in es else -edge[i,j]])
    def card(lits,bound,kind):
        if kind=="atmost" and bound>=len(lits):
            return
        if (kind=="atleast" and bound>len(lits)) or bound<0:
            F.append([])
            return
        F.extend(getattr(CardEnc,kind)(lits=lits,bound=bound,vpool=pool,
                                       encoding=EncType.seqcounter).clauses)
    for i in range(n):
        L = [edge[i,j] for j in bits(allow[i])]
        I = [edge[j,i] for j in bits(col[i])]
        card(L,needL[i],"equals" if X>>i&1 else "atleast")
        card(I,needR[i],"equals" if Y>>i&1 else "atleast")
        # h <= n+z-1 bounds the TOTAL degree excess above 4 on R and C.
        if R>>i&1:
            card(L,4+a-2*z-1-q,"atmost")
        if C>>i&1:
            card(I,4+b-2*z-1-q,"atmost")
    heavy = [(i,j) for i in bits(R) for j in bits(C) if i!=j]
    card([edge[e] for e in heavy],n+z-1,"atmost")
    for i,u in combinations(bits(R),2):
        for j,v in combinations(bits(C),2):
            h = ((i,j),(i,v),(u,j),(u,v))
            if all(e in edge for e in h):
                F.append([-edge[e] for e in h])

    # Precompute which rows/columns would need one or >=2 crossing arcs
    # in a proposed cut, just to meet the degree requirements.
    def deficits(masks,degree):
        one,two = [],[]
        for H in range(f+1):
            o = t = 0
            for i,r in enumerate(masks):
                d = degree[i]-(r & ~H).bit_count()
                if d>=1:
                    o |= 1<<i
                if d>=2:
                    t |= 1<<i
            one.append(o)
            two.append(t)
        return one,two
    ml,bl = deficits(allow,needL)
    mr,br = deficits(col,needR)
    pinned_to = [sum(1<<i for i in bits(X) if pin[i]&T) for T in range(f+1)]
    supports = {e:{} for e in heavy}
    rows_to = {}
    for A,T,S in partitions(n):
        if A & (pinned_to[T]|bl[T]) or T & br[A]:
            continue
        L,H = A&ml[T],T&mr[A]
        if not (L or H):
            clause = []
            for i in bits(A):
                k = (i,T)
                if k not in rows_to:
                    rows_to[k] = tuple(edge[i,j] for j in bits(allow[i]&T))
                clause.extend(rows_to[k])
            F.append(clause)
        if L.bit_count()>1 or H.bit_count()>1:
            continue
        tails = (L or A)&R
        heads = (H or T)&C
        for i in bits(tails):
            for j in bits(heads):
                options = supports[i,j]
                if S in options:
                    l,r = options[S]
                    options[S] = (l&A,r&T)
                else:
                    options[S] = (A,T)

    # For each present heavy arc, select a possible separator and require
    # a real unique-crossing cut. The intersection for a fixed separator
    # only forces memberships that ALL its admissible cuts already have.
    left,right = {},{}
    for e in heavy:
        u,v = e
        x = edge[e]
        aa = left[e] = [pool.id() for _ in range(n)]
        tt = right[e] = [pool.id() for _ in range(n)]
        for i in range(n):
            F.append([-aa[i],-tt[i]])
        F.extend([[-x,aa[u]],[-x,tt[v]]])
        choices = []
        for S,(commonA,commonT) in supports[e].items():
            w = pool.id()
            choices.append(w)
            F.append([-w,x])
            for i in bits(f^S):
                if commonA>>i&1:
                    F.append([-w,aa[i]])
                elif commonT>>i&1:
                    F.append([-w,tt[i]])
                else:
                    F.append([-w,aa[i],tt[i]])
        F.append([-x]+choices)
        for i in range(n):
            for j in bits(allow[i]):
                if (i,j)!=e:
                    F.append([-aa[i],-tt[j],-edge[i,j]])
    # Lemma 2.1: we can use the paper's related fragments as the cuts.
    for e,g in combinations(heavy,2):
        if e[1]==g[1]:
            F.extend([[-p,-s] for p,s in zip(left[e],left[g])])
        if e[0]==g[0]:
            F.extend([[-p,-s] for p,s in zip(right[e],right[g])])

    # Involutions of the fixed interface, including row swaps accompanied
    # by column swaps. Each lex leader is satisfied by the lex-minimum label.
    sym = set()
    yy = list(bits(Y))
    for j,k in combinations(yy,2):
        if all(((r>>j)^(r>>k))&1==0 for r in pin):
            p = list(range(n))
            p[j],p[k] = k,j
            sym.add(tuple(p))
    profiles = {j:sum(1<<i for i in bits(X) if (i,j) in es) for j in yy}
    for i,k in combinations(bits(X),2):
        p = list(range(n))
        p[i],p[k] = k,i
        def sw(v):
            return v^((1<<i)|(1<<k)) if ((v>>i)^(v>>k))&1 else v
        valid = True
        for v in set(profiles.values()):
            js = [j for j in yy if profiles[j]==v]
            ks = [j for j in yy if profiles[j]==sw(v)]
            if len(ks)!=len(js):
                valid = False
                break
            for j,h in zip(js,ks):
                p[j] = h
        if valid:
            sym.add(tuple(p))
    for i,k in combinations(bits(Z),2):
        p = list(range(n))
        p[i],p[k] = k,i
        sym.add(tuple(p))
    for p in sorted(sym):
        assert all(p[p[i]]==i for i in range(n)) and {(p[i],p[j]) for i,j in es}==es
        pairs = [(x,edge[p[i],p[j]]) for (i,j),x in edge.items()
                 if x<edge[p[i],p[j]] and not ((X>>i&1) and (Y>>j&1))]
        prefix = []
        for h,(x,y) in enumerate(pairs):
            F.append(prefix+[-x,y])
            if h+1<len(pairs):
                w = pool.id()
                F.extend([prefix+[x,y,w],prefix+[-x,-y,w]])
                prefix = [-w]
    return F,edge

def run():
    start = monotonic()
    stop = start+275
    for n in (11,12):
        deadline = min(stop,start+90) if n==11 else stop
        jobs = []
        excluded = []
        for a in range(4,n//2+1):
            for b in range(a,n-a+1):
                z = n-a-b
                t,hi = max(0,3-z),a-2*z-1
                if t>hi:
                    excluded.append((a,b,z))
                else:
                    for q in range(hi,t-1,-1):
                        jobs.extend((a,b,E) for E in shapes(a,b,t,q))
        print("n",n,"degree/forest-excluded (a,b,z)",excluded,
              "remaining interface-shape counts",
              sorted(Counter((a,b,len(E)) for a,b,E in jobs).items()),flush=True)
        todo = jobs.copy()
        solved = Counter()
        for sweep in range(2):
            late = []
            for h,(a,b,E) in enumerate(todo):
                if monotonic()>deadline-1:
                    late.extend(todo[h:])
                    break
                F,edge = build(n,a,b,E)
                timeleft = deadline-monotonic()
                allowance = max(.08,timeleft/max(1,len(todo)-h))
                if sweep==0:
                    allowance = min(allowance,6 if n==11 else 3.5)
                with Solver(name='g4',bootstrap_with=F) as solver:
                    timer = Timer(allowance,solver.interrupt)
                    timer.daemon = True
                    timer.start()
                    try:
                        ans = solver.solve_limited(expect_interrupt=True)
                    finally:
                        timer.cancel()
                        timer.join()
                    if ans is True:
                        model = set(solver.get_model())
                        raw = [1<<i for i in range(n)]
                        for (i,j),x in edge.items():
                            if x in model:
                                raw[i] |= 1<<j
                        print("SAT",n,a,b,E,flush=True)
                        audit(raw)
                        return
                    if ans is False:
                        solved[a,b,len(E)] += 1
                    else:
                        late.append((a,b,E))
            todo = late
            print("n",n,"sweep",sweep+1,"cumulative UNSAT shapes",
                  sorted(solved.items()),"unresolved",len(todo),
                  "elapsed",round(monotonic()-start,1),flush=True)
            if not todo:
                break
        if todo:
            print("unresolved representatives (a,b,local X-to-Y edges)",todo,flush=True)
        else:
            assert sum(solved.values())==len(jobs)
            print("NO ZERO-OPTIMUM GRAPH AT ORDER",n,flush=True)

run()
```
