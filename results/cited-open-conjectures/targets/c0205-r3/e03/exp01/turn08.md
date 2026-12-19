```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# With one vertex outside A union B at n=12, the counts force
# (a,b,q,h)=(5,6,2,12), up to reversal. With two or more outside,
# no profile remains. Complete the paired-base search at this order.
start = monotonic()
n, a, b = 12, 5, 6
F = (1 << n)-1
A, B, Z = 31, 63 << 5, 1 << 11
cols = [0,1,2,3,4,11]
rows = [5,6,7,8,9,10,11]

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def rect(x,y):
    return sum(y << (n*i) for i in bits(x))

AB = rect(A,B)
HEAVY = rect(B|Z,A|Z)
LIGHT = rect(F,F) & ~(HEAVY | sum(1 << ((n+1)*i) for i in range(n)))
ids = lambda mask: [i+1 for i in bits(mask)]

profiles = [(u,v,q,h) for u in range(4,n) for v in range(u,n-u+1)
            for h in range(2*n-u-v) for q in range(max(0,3-(n-u-v)),3*u+1)
            if 3*(u+v)+h-q >= 4*n-u and u+v<n]
assert profiles == [(5,6,2,12)]
print("remaining profiles",profiles,flush=True)

def marked_trees():
    masks = []
    for G in nx.nonisomorphic_trees(13):
        coloring = nx.algorithms.bipartite.color(G)
        c = [i for i in G if coloring[i]]
        r = [i for i in G if not coloring[i]]
        if len(c)>len(r):
            c,r = r,c
        if len(c)!=6 or max(G.degree(x) for x in r)>4:
            continue
        if sum(max(0,G.degree(y)-4) for y in c)>1:
            continue
        seen = set()
        for y in c:
            @lru_cache(None)
            def root(i,par):
                return ("z" if i==y else "v")+"("+''.join(sorted(
                    root(j,i) for j in G[i] if j!=par))+")"
            for x in r:
                if G.has_edge(x,y):
                    continue
                key = root(x,-1)
                if key in seen:
                    continue
                seen.add(key)
                cc = sorted(set(c)-{y},key=lambda i:(G.degree(i),i))+[y]
                rr = sorted(set(r)-{x},key=lambda i:(G.degree(i),i))+[x]
                H = sum(1 << (rows[i]*n+cols[j])
                        for i,u in enumerate(rr) for j,v in enumerate(cc) if G.has_edge(u,v))
                assert H.bit_count()==12 and not H & (1 << (n*n-1))
                masks.append(H)
            root.cache_clear()
    assert len(set(masks))==len(masks)
    return sorted(masks)

hs = marked_trees()

# q=2 must be a matching: deleting z and a one-vertex cover would
# otherwise block A from B. Collect all possible two-deletion cuts.
raw = []
for i,j in combinations(range(n),2):
    alive = F^(1<<i)^(1<<j)
    X = alive
    while X:
        Y = alive^X
        xa,ya,xb,yb = X&A,Y&A,(X&B)>>a,(Y&B)>>a
        ac = ya | (1<<a if Y&Z else 0)
        br = xb | (1<<b if X&Z else 0)
        if (min(X.bit_count(),Y.bit_count())>=2 and ac and br
            and xa.bit_count()*max(0,3-a+ac.bit_count())<=min(2,xa.bit_count(),b-yb.bit_count())
            and yb.bit_count()*max(0,3-b+br.bit_count())<=min(2,yb.bit_count(),a-xa.bit_count())):
            raw.append((rect(X,Y),(xa,ac),(yb,br)))
        X = (X-1)&alive

nb = (len(raw)+7)//8
cv = [bytearray(nb) for _ in range(n*n)]
tabs = [{},{}]
neg = []
for t,(box,pa,pb) in enumerate(raw):
    k,bit = t//8,1<<(t%8)
    neg.append(box&LIGHT)
    for e in bits(box):
        cv[e][k] |= bit
    for tab,pat in zip(tabs,(pa,pb)):
        if pat not in tab:
            tab[pat] = bytearray(nb)
        tab[pat][k] |= bit
cross = [int.from_bytes(g,'little') for g in cv]
tabs = [{pat:int.from_bytes(g,'little') for pat,g in tab.items()} for tab in tabs]
del raw, cv
print("marked colored tree types after degree bounds",len(hs),"rectangles",len(neg),flush=True)

# For each side, enforce exact feasibility of its local degree problem
# in each rectangle. The dummy column of demand two represents the two
# distinct cross-matching endpoints. The displayed capacitated Hall test
# is the bipartite flow min-cut inequality for EVERY subset of low rows.
def compile_side(t,tab):
    L = (1<<t)-1
    pats = list(tab)
    groups = [tab[k] for k in pats]
    allowed = np.array([[(L & ~(1<<j)) & (~x if (y>>j)&1 else L)
                         for j in range(t+1)] for x,y in pats],dtype=np.int16)
    U = np.arange(1,L+1,dtype=np.int16)
    pc = np.array([v.bit_count() for v in range(L+1)],dtype=np.int8)
    caps = pc[allowed[:,None,:] & U[None,:,None]]
    required = 3*pc[U]-np.minimum(2,pc[U])
    @lru_cache(None)
    def mask(demand):
        if min(demand)<0:
            return 0
        ok = (np.minimum(caps,np.array(demand,dtype=np.int8)).sum(axis=2,dtype=np.int16)
              >= required).all(axis=1)
        res = 0
        for t0 in np.flatnonzero(ok):
            res |= groups[t0]
        return res
    return mask

localA = compile_side(a,tabs[0])
localB = compile_side(b,tabs[1])
del tabs

def failures(D):
    U = [0]*(1<<n)
    for X in range(1,1<<n):
        u = X & -X
        U[X] = U[X^u]|D[u.bit_length()-1]|u
        if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
            yield rect(X,F^U[X])

def audit(D):
    T = [sum(1<<i for i,r in enumerate(D) if r&(1<<j)) for j in range(n)]
    deg = [(t.bit_count(),r.bit_count()) for t,r in zip(T,D)]
    assert (3,3) not in deg
    def reach(M,x,live):
        seen = front = 1<<x
        while front:
            v = 0
            for i in bits(front):
                v |= M[i]
            front = v&live&~seen
            seen |= front
        return seen
    dels = [sum(1<<i for i in s) for k in range(3) for s in combinations(range(n),k)]
    for S in dels:
        L = F^S
        x = next(bits(L))
        assert reach(D,x,L)==reach(T,x,L)==L
    E = [(x,y) for x,r in enumerate(D) for y in bits(r)]
    cuts = []
    for x,y in E:
        D[x] ^= 1<<y
        for S in dels:
            if S&((1<<x)|(1<<y)):
                continue
            X = reach(D,x,F^S)
            if not X&(1<<y):
                break
        else:
            raise AssertionError(("noncritical",x,y))
        D[x] |= 1<<y
        assert [(u,v) for u in bits(X) for v in bits(D[u]&(F^(X|S)))]==[(x,y)]
        cuts.append((x,y,S,X))
    def expands(R):
        U = [0]*(1<<n)
        for X in range(1,1<<n):
            u = X&-X
            U[X] = U[X^u]|R[u.bit_length()-1]
            if X.bit_count()<=n-3 and U[X].bit_count()<X.bit_count()+3:
                return False
        return True
    R = [r|(1<<i) for i,r in enumerate(D)]
    for i in range(n):
        R[i] ^= 1<<i
        if not expands(R):
            R[i] |= 1<<i
    assert expands(R)
    for i,r in enumerate(R):
        for j in bits(r):
            R[i] ^= 1<<j
            assert not expands(R)
            R[i] |= 1<<j
    print("COUNTEREXAMPLE base row masks",R,"p identity; arcs",E,"(in,out)",deg,
          "strong deletion sets",len(dels),"cuts (tail,head,S mask,X mask)",cuts,flush=True)

def decide(H):
    es = list(bits(H))
    dc = tuple(sum(bool(H&(1<<(i*n+j))) for i in rows) for j in cols)
    dr = tuple(((H>>(i*n))&F).bit_count() for i in rows)
    # m=43. All seven high rows have outdegree four. Exactly one
    # of the six high columns has indegree five, and the rest have four.
    right = localB(tuple(4-d for d in dr))
    options = [right&localA(tuple(4+(j==k)-d for j,d in enumerate(dc))) for k in range(a+1)]
    live = 0
    for g in options:
        live |= g
    prefix = [0]
    for e in es:
        prefix.append(prefix[-1]|cross[e])
    after = 0
    w = []
    for i in reversed(range(len(es))):
        e = es[i]
        v = live&cross[e]&~(prefix[i]|after)
        if not v:
            return "no individual rectangle"
        w.append((v,e))
        after |= cross[e]
    possible = [j for j,g in enumerate(options) if all(g&v for v,e in w)]
    if not possible:
        return "incompatible degree-five locations"
    live = 0
    for j in possible:
        live |= options[j]
    todo = sorted([(v&live,e) for v,e in w],key=lambda t:t[0].bit_count(),reverse=True)
    P = IDPool(start_from=n*n+1)
    with Solver(name='g4') as s:
        def interval(M,lo,hi):
            vs = ids(M)
            if lo>hi or hi<0 or lo>len(vs):
                s.add_clause([])
                return
            if lo>0:
                s.append_formula(CardEnc.atleast(vs,lo,vpool=P,encoding=EncType.seqcounter).clauses)
            if hi<len(vs):
                s.append_formula(CardEnc.atmost(vs,hi,vpool=P,encoding=EncType.seqcounter).clauses)
        for i in bits(A):
            interval(rect(1<<i,F)&LIGHT,3,3)
            for u,v in combinations(ids(rect(1<<i,B)),2):
                s.add_clause([-u,-v])
        for j in bits(B):
            interval(rect(F,1<<j)&LIGHT,3,3)
            for u,v in combinations(ids(rect(A,1<<j)),2):
                s.add_clause([-u,-v])
        interval(AB,2,2)
        for k,j in enumerate(cols):
            k0 = 4-dc[k]
            interval(rect(A,1<<j)&LIGHT,k0+(possible==[k]),k0+(k in possible))
        for i,d in zip(rows,dr):
            interval(rect(1<<i,B)&LIGHT,4-d,4-d)
        gates = {}
        def impose(v,e):
            if v.bit_count()>100:
                X = [P.id() for _ in range(n)]
                Y = [P.id() for _ in range(n)]
                S = [P.id() for _ in range(n)]
                s.append_formula(CardEnc.atmost(S,2,vpool=P,encoding=EncType.seqcounter).clauses)
                for i in range(n):
                    s.add_clause([X[i],Y[i],S[i]])
                    s.add_clause([-X[i],-Y[i]])
                s.add_clause([X[e//n]])
                s.add_clause([Y[e%n]])
                for f in es:
                    if f!=e:
                        s.add_clause([-X[f//n],-Y[f%n]])
                for f in bits(LIGHT):
                    s.add_clause([-X[f//n],-Y[f%n],-f-1])
                return
            small = []
            for z in sorted({neg[i] for i in bits(v)},key=lambda m:(m.bit_count(),m)):
                if not any(t&z==t for t in small):
                    small.append(z)
            common = small[0]
            for z in small[1:]:
                common &= z
            for u in ids(common):
                s.add_clause([-u])
            if common in small:
                return
            opts = []
            for z in small:
                rem = z^common
                if rem not in gates:
                    g = P.id()
                    gates[rem] = g
                    for u in ids(rem):
                        s.add_clause([-g,-u])
                opts.append(gates[rem])
            s.add_clause(opts)
        impose(*todo.pop())
        while True:
            s.conf_budget(30000)
            res = s.solve_limited()
            if res is None:
                return "UNKNOWN"
            if not res:
                return "UNSAT"
            model = set(s.get_model())
            light = sum(1<<e for e in bits(LIGHT) if e+1 in model)
            survive = live
            for e in bits(light):
                survive &= ~cross[e]
            bad = [u for u in reversed(todo) if not u[0]&survive][:3]
            if bad:
                for u in bad:
                    impose(*u)
                    todo.remove(u)
                continue
            D = [((H|light)>>(i*n))&F for i in range(n)]
            f = list(failures(D))
            if not f:
                audit(D)
                return "COUNTEREXAMPLE"
            for box in f:
                assert not box&H
                s.add_clause(ids(box&LIGHT))

hist = Counter()
for index,H in enumerate(hs):
    if monotonic()-start>235:
        break
    ans = decide(H)
    hist[ans] += 1
    if ans=="UNKNOWN":
        print("UNKNOWN tree index",index,hex(H),flush=True)
    if ans=="COUNTEREXAMPLE":
        break
print("outcomes",dict(hist),"visited",sum(hist.values()),"unvisited",len(hs)-sum(hist.values()))
```
