```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

@lru_cache(None)
def forests(n):
    if n == 0:
        return ((),)
    return tuple((t,) + r for k in range(1,n+1) for ch in forests(k-1)
                 for t in [(k,ch)] for r in forests(n-k) if not r or t <= r[0])

def core(f):
    a = []
    def visit(t,m):
        i = len(a)
        a.append(m)
        for u in t[1]:
            visit(u,m | 1<<i)
    for t in f:
        visit(t,0)
    return tuple(sum(1<<j for j in range(len(a))
                     if i != j and not ((a[i]>>j | a[j]>>i)&1))
                 for i in range(len(a)))

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def paths6(g):
    def dfs(v,allow,path):
        opts = g[v] & allow
        if len(path)==5:
            for w in bits(opts):
                if path[0] < w:
                    yield path+(w,)
        else:
            for w in bits(opts):
                yield from dfs(w,allow & ~g[v],path+(w,))
    full = (1<<len(g))-1
    for v in range(len(g)):
        yield from dfs(v,full ^ (1<<v),(v,))

def paired(p,b):
    s=len(p)
    return (tuple(x | 1<<(s+i) for i,x in enumerate(p)) +
            tuple((x<<s) | 1<<i | 1<<(2*s) for i,x in enumerate(b)) +
            ((((1<<s)-1)<<s),))

pairs4=list(combinations(range(4),2))
def rows4(m):
    a=[0]*4
    for k,(i,j) in enumerate(pairs4):
        if m>>k&1:
            a[i] |= 1<<j
            a[j] |= 1<<i
    return tuple(a)

lookup={}
for m in range(64):
    ok=[v for v in range(64)
        if next(paths6(paired(rows4(m),rows4(v))),None) is None]
    if ok:
        lookup[m]=63
        for v in ok:
            lookup[m] &= v

def lower(p):
    s=len(p)
    b=[0]*s
    for I in combinations(range(s),4):
        m=sum(((p[I[i]]>>I[j])&1)<<k for k,(i,j) in enumerate(pairs4))
        if m not in lookup:
            return None
        for k in bits(lookup[m]):
            i,j=(I[u] for u in pairs4[k])
            b[i] |= 1<<j
            b[j] |= 1<<i
    return tuple(b)

# Run full 24-vertex completion SAT on the largest minimum covers first.
# A particularly useful exact necessary condition for a counterexample:
# for EACH x, R-N[x] contains an induced hole. Otherwise h and x park,
# and the roamer wins on the robber's (connected chordal) component.
# Witnesses are induced 2-regular subgraphs of order 4..6 with no triangle.
# Such a witness exists iff there is a hole in a P6-free residual.
def test(cap,d,p,b,seconds):
    start=monotonic()
    s=len(p)
    # P, selected B, h, extra R, unselected neighbors of h.
    h=2*s
    X=list(range(h+1,h+1+23-d-s))
    P=list(range(s))
    B=list(range(s,2*s))
    R=P+X
    D=B+list(range(h+1+len(X),24))
    assert len(R)+len(D)+1==24 and len(D)==d
    pool=IDPool()
    sol=Solver(name="g3")
    true=pool.id()
    sol.add_clause([true])
    def add(lits):
        if true not in lits:
            sol.add_clause([v for v in lits if v != -true])
    def bound(lits,k,sign=1,guard=None):
        lits=[a*sign for a in lits]
        k-=lits.count(true)
        lits=[v for v in lits if abs(v)!=true]
        if k>=len(lits):
            return
        tail=[] if guard is None else [-guard]
        if k<0:
            add(tail)
        elif k==0:
            for v in lits:
                add([-v]+tail)
        else:
            for c in CardEnc.atmost(lits,bound=k,vpool=pool,
                                    encoding=EncType.seqcounter).clauses:
                add(c+tail)
    def atleast(lits,k,guard=None):
        bound(lits,len(lits)-k,-1,guard)
    def conjunction(lits):
        if -true in lits:
            return -true
        lits=[v for v in lits if v!=true]
        if not lits:
            return true
        if len(lits)==1:
            return lits[0]
        v=pool.id()
        for a in lits:
            add([-v,a])
        add([v]+[-a for a in lits])
        return v
    E=[[-true]*24 for _ in range(24)]
    for i,j in combinations(range(24),2):
        if h in (i,j):
            val=true if (j if i==h else i) in D else -true
        elif i in P and j in P:
            val=true if p[i]>>j&1 else -true
        elif i in P and j in B:
            val=true if i==j-s else -true
        elif i in B and j in B and b[i-s]>>(j-s)&1:
            val=true
        else:
            val=pool.id()
        E[i][j]=E[j][i]=val
    for v in range(24):
        bound(E[v],cap)
    for z in X:
        add([E[z][v] for v in B])
    for v in B:
        opts=[v-s]+X
        add([conjunction([E[v][a],E[v][c],-E[a][c]])
             for a,c in combinations(opts,2)])
    # Lex-order interchangeable extras by their selected-leaf and P columns.
    for a,c in zip(X,X[1:]):
        prefix=true
        for v in B+P:
            u,w=E[a][v],E[c][v]
            add([-prefix,u,-w])
            same=pool.id()
            add([-same,-u,w]); add([-same,u,-w])
            add([same,u,w]); add([same,-u,-w])
            prefix=conjunction([prefix,same])
    W={}
    for x in R+D:
        vs=[v for v in R if v!=x and E[x][v]!=true]
        marks={v:pool.id() for v in vs}
        W[x]=marks
        L=list(marks.values())
        atleast(L,4); bound(L,6)
        for v,t in marks.items():
            add([-t,-E[x][v]])
            adj=[conjunction([marks[w],E[v][w]]) for w in vs if w!=v]
            atleast(adj,2,t); bound(adj,2,guard=t)
    initial=sol.nof_clauses()
    visits=cuts=tri=dom=0
    known=set()
    # Full induced-P6 checks include every private representative choice,
    # including simultaneous substitutions and extras in different rows.
    status="TIME"
    example=None
    while monotonic()-start < seconds:
        sol.conf_budget(350)
        sat=sol.solve_limited()
        if sat is None:
            continue
        if sat is False:
            status="UNSAT"
            break
        visits+=1
        pos=set(v for v in sol.get_model() if v>0)
        def val(l):
            return (l in pos) if l>0 else (-l not in pos)
        G=[sum(1<<j for j in range(24) if val(E[i][j])) for i in range(24)]
        changed=False
        for x,m in W.items():
            ww=[v for v,q in m.items() if q in pos]
            for a,c,e in combinations(ww,3):
                if G[a]>>c&1 and G[a]>>e&1 and G[c]>>e&1:
                    add([-m[a],-m[c],-m[e],-E[a][c],-E[a][e],-E[c][e]])
                    tri+=1
                    changed=True
        for x,y in combinations(R+D,2):
            if all(v in (x,y) or ((G[x]|G[y])>>v)&1 for v in R):
                pair=(x,y)
                assert pair not in known
                known.add(pair)
                add([conjunction([-E[x][v],-E[y][v]])
                     for v in R if v not in pair])
                dom+=1
                changed=True
        for q in paths6(G):
            add([(-1 if j==i+1 else 1)*E[q[i]][q[j]]
                 for i,j in combinations(range(6),2)])
            cuts+=1
            changed=True
        if not changed:
            status="P6_FREE_RELAXATION"
            example=tuple(G)
            break
    sol.delete()
    return status,(visits,cuts,tri,dom),example

jobs=[]
for cap,d,s in [(9,9,9),(8,8,8),(7,7,7),(9,9,8),(9,8,8)]:
    group=[]
    for f in forests(s):
        p=core(f)
        b=lower(p)
        if b is None:
            continue
        rem=[cap-2-v.bit_count() for v in b]
        if (min(rem)>=1 and sum(rem)>=23-d-s
                and max(x.bit_count()+1 for x in p)<=cap):
            group.append((cap,d,p,b))
    group.sort(key=lambda t:(-sum(v.bit_count() for v in t[2]),
                             -sum(v.bit_count() for v in t[3]),t[2]))
    print("cell", (cap,d,s),"after all four-index restrictions", len(group),flush=True)
    jobs.append(group)
deadline=monotonic()+253
for i in range(max(map(len,jobs))):
    for group in jobs:
        if i>=len(group) or monotonic()>deadline:
            continue
        cap,d,p,b=group[i]
        status,stats,example=test(cap,d,p,b,min(7,max(1,deadline-monotonic())))
        print((cap,d,len(p)),i,p,status,"models,P6,triangle,dom-pair cuts",stats,
              "relaxation masks" if example else "", example or "",flush=True)
```
