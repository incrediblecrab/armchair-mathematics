```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations, product
from collections import Counter, defaultdict
from functools import reduce
from operator import or_
from math import comb
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
A = range(4)
V = range(25)
AP = list(C(A, 2))
VP = list(C(V, 2))
mult = [u for u in range(1,16) if u.bit_count() >= 2]
P = []
for s in (26,27,28):
    for r in range(5,s-20):
        zs = [z for z in CW(mult,r) if sum(u.bit_count()-1 for u in z)==s-21]
        for m in CW(range(5),4):
            if sum(m)!=21-r:
                continue
            maps = [[sum(1<<p[i] for i in A if u>>i&1) for u in range(16)]
                    for p in permutations(A) if tuple(m[i] for i in p)==m]
            for z in zs:
                d = tuple(m[i]+sum(u>>i&1 for u in z) for i in A)
                if min(d)<6 or any(2+m[i]+m[j]+z.count(1<<i|1<<j)>12 for i,j in AP):
                    continue
                if any(tuple(sorted(f[u] for u in z))<z for f in maps):
                    continue
                P.append((s,m,z,d))
assert Counter(p[0] for p in P)=={26:4,27:29,28:177}

# Multiplicities implement gated cardinalities. Audit both polarities first.
with Solver(name="mc") as g:
    g.add_atmost([1,2,3,4,4],3)
    for v in product((False,True),repeat=4):
        assert g.solve(assumptions=[i if b else -i for i,b in enumerate(v,1)]) == (sum(v[:3])+2*v[3]<=3)

def setup(profile, budget):
    s,m,z,d = profile
    sup = [1<<i for i in A for _ in range(m[i])] + list(z)
    cl = [[v for v in range(4,25) if sup[v-4]==1<<i] for i in A]
    U = list(range(25-len(z),25))
    g = Solver(name="mc")
    g.add_clause([1])
    top = 1
    def new():
        nonlocal top
        top += 1
        return top
    B = [[-1]*25 for _ in V]
    opts = []
    for i,j in VP:
        if i<4:
            b = 1 if j>=4 and sup[j-4]>>i&1 else -1
        elif sup[i-4]==sup[j-4] and sup[i-4].bit_count()==1:
            b = 1
        else:
            b = new()
            opts.append(b)
        B[i][j]=B[j][i]=b
    def clause(L):
        L = set(L)
        if 1 not in L and not any(-a in L for a in L):
            g.add_clause(list(L-{-1}))
    def le(L,k,gate=1):
        if gate==-1:
            return
        k -= L.count(1)
        L = [x for x in L if abs(x)!=1]
        if k<0:
            clause([-gate])
        elif k<len(L):
            if gate==1:
                g.add_atmost(L,k)
            else:
                g.add_atmost(L+[gate]*(len(L)-k),len(L))
    def ge(L,k,gate=1):
        le([-x for x in L],len(L)-k,gate)
    def within(S):
        return [B[i][j] for i,j in C(S,2)]
    fixed = sum(B[i][j]==1 for i,j in VP)
    le(opts,budget-fixed)
    ge(opts,budget-fixed)

    # Deduplicate and prune by vertex containment: each blocker is the
    # complete pair set on its Q+X, and all those pairs are optional.
    sets = set()
    for q in range(1,min(5,len(U))+1):
        for I in C(range(len(z)),q):
            J = reduce(or_, (z[i] for i in I))
            Q = sum(1<<U[i] for i in I)
            for K in C([i for i in A if J>>i&1],max(0,J.bit_count()+1-q)):
                for X in product(*(cl[i] for i in K)):
                    sets.add(Q | sum(1<<v for v in X))
    primes = set()
    sole = defaultdict(list)
    for h in sorted(sets,key=lambda q:(q.bit_count(),q)):
        t = (h-1)&h
        while t and t not in primes:
            t = (t-1)&h
        if t:
            continue
        primes.add(h)
        L = within([v for v in V if h>>v&1])
        assert all(x>1 for x in L)
        g.add_clause(L)
        w = new()
        le(L,1,w)
        for x in L:
            sole[x].append(w)
    for x in opts:
        g.add_clause([-x]+sole[x])

    # The minimum anchor-weight condition under replacing a single anchor.
    base = list(d)+[d[u.bit_length()-1] if u.bit_count()==1 else 6 for u in sup]
    for v in range(4,25):
        ge(B[v],base[v])
    if sum(base)>2*budget:
        g.add_clause([])
    slack = 2*budget-sum(base)
    thresholds = {}
    def at(v,t):
        if t<=base[v]:
            return 1
        if v<4 or t>base[v]+slack or t>24:
            return -1
        if (v,t) not in thresholds:
            w = new()
            thresholds[v,t]=w
            ge(B[v],t,w)
            le(B[v],t-1,-w)
        return thresholds[v,t]
    extra = [at(v,t) for v in range(4,25) for t in range(base[v]+1,min(13,base[v]+slack)+1)]
    le(extra,slack)

    def neighbour6(v,w):
        b = B[v][w]
        a = -at(w,7)
        if b==-1 or a==-1:
            return -1
        if b==1:
            return a
        if a==1:
            return b
        p = new()
        clause([-p,b]); clause([-p,a])
        return p
    for v in V:
        if base[v]==6:
            clause([at(v,7)]+[neighbour6(v,w) for w in V if w!=v])

    for i in A:
        T = [v for v in V if v!=i and B[i][v]==-1]
        N = [v for v in V if B[i][v]==1]
        n = len(T)
        low = 58 if n==18 else sum(comb((n+t)//3,2) for t in range(3))
        ge(within(T),low)
        le(within(T),4*n-10)
        for v in T:
            ge([B[v][w] for w in T],n-13)
        # E-e(T) = sum_{v in N}d(v) - e(N).
        nn = within(N)
        inc = [at(v,t) for v in N for t in range(base[v]+1,min(13,base[v]+slack)+1)]
        le(inc+[-x for x in nn],budget-low+len(nn)-sum(base[v] for v in N))

    sector_min = {(2,4):[0,2,5,10,17], (3,3):[0,3,6,12,18],
                  (3,4):[0,3,9,15], (4,4):[0,7,13]}
    sectors = []
    for i,j in AP:
        tag = 1<<i|1<<j
        T = [i,j]+cl[i]+cl[j]+[v for v in U if sup[v-4]==tag]
        sectors.append(T)
        q,n = z.count(tag),len(T)
        f = comb(m[i]+1,2)+comb(m[j]+1,2)+2*q
        ge(within(T),f+sector_min[m[i],m[j]][q])
        le(within(T),4*n-10)
        for v in T:
            ge([B[v][w] for w in T],n-6)
        for v,w in C(T,2):
            # With the other two anchors, every red vw is a red K4.
            target = d[i]+d[j]
            for t in range(base[v],target-base[w]):
                clause([B[v][w],at(v,t+1),at(w,target-t)])

    # Adjacent transpositions preserving the marked partition. This is
    # the pairwise necessary condition for the lexicographically least
    # upper triangle over all permutations internal to support classes.
    for u in set(sup):
        W = [v for v in range(4,25) if sup[v-4]==u]
        for v,w in zip(W,W[1:]):
            equal = 1
            for y in V:
                if y==v or y==w:
                    continue
                a,b = B[v][y],B[w][y]
                if a==b:
                    continue
                clause([-equal,-a,b])
                nxt = new()
                clause([-equal,-a,-b,nxt]); clause([-equal,a,b,nxt])
                equal=nxt
    return g,B,at,sectors,len(primes)

def bits(h):
    while h:
        b=h&-h
        yield b.bit_length()-1
        h-=b

def cliques(B,S,k):
    if k==0:
        yield ()
        return
    while S.bit_count()>=k:
        h=S&-S
        S^=h
        v=h.bit_length()-1
        for t in cliques(B,S&B[v],k-1):
            yield (v,)+t

def check_order(S,blue,B,conflicts=5000):
    # A proof core consists only of optional edges; it also blocks
    # supergraphs beyond the current edge budget.
    n=len(S)
    pairs=list(C(range(n),2))
    t={p:i+1 for i,p in enumerate(pairs)}
    def lt(i,j):
        return t[i,j] if i<j else -t[j,i]
    opt={(i,j):B[S[i]][S[j]] for i,j in pairs
         if blue[S[i]]>>S[j]&1 and B[S[i]][S[j]]>1}
    sel={e:len(t)+1+k for k,e in enumerate(opt)}
    rev={v:opt[e] for e,v in sel.items()}
    with Solver(name="g4") as g:
        for i,j,k in C(range(n),3):
            g.add_clause([-t[i,j],-t[j,k],t[i,k]])
            g.add_clause([t[i,j],t[j,k],-t[i,k]])
        for h in sel.values():
            g.add_clause([h,-h])
        for loops in range(22):
            g.conf_budget(conflicts)
            ans=g.solve_limited(assumptions=list(rev))
            if ans is False:
                return False,[-rev[h] for h in (g.get_core() or [])]
            if ans is None:
                return None,None
            positive=set(x for x in g.get_model() if x>0)
            seq=sorted(range(n),key=lambda j:sum((t[i,j] in positive if i<j else t[j,i] not in positive)
                                                  for i in range(n) if i!=j))
            hits=0
            for a,b,c,d,e,f in C(seq,6):
                path=((a,f),(b,f),(b,e),(c,e),(c,d))
                if all(blue[S[i]]>>S[j]&1 for i,j in path):
                    cmp=[-lt(i,j) for i,j in zip((a,b,c,d,e),(b,c,d,e,f))]
                    edges=[tuple(sorted(p)) for p in path]
                    g.add_clause(cmp+[-sel[p] for p in edges if p in sel])
                    hits+=1
                    if hits==250:
                        break
            if not hits:
                return True,[S[v] for v in seq]
        return None,None

def run(profile,e,counts):
    s,m,z,d=profile
    g,B,at,sectors,np=setup(profile,e)
    with g:
        for it in range(12):
            g.conf_budget(650 if it==0 else 400)
            ans=g.solve_limited()
            if ans is not True:
                return "UNSAT" if ans is False else "UNKNOWN"
            pos=set(v for v in g.get_model() if v>0)
            blue=[sum(1<<j for j in V if B[i][j] in pos) for i in V]
            red=[((1<<25)-1)^h^(1<<i) for i,h in enumerate(blue)]
            deg=[h.bit_count() for h in blue]
            assert sum(deg)==2*e and not next(cliques(red,(1<<25)-1,5),None)
            assert all(next(cliques(red,red[i]&red[j],3),None) is not None
                       for i,j in VP if B[i][j]>1 and blue[i]>>j&1)
            counts["minimal_optional_models"]+=1
            cuts=set()
            for T in cliques(blue,(1<<25)-1,6):
                cuts.add(tuple(-B[i][j] for i,j in C(T,2) if B[i][j]!=1))
            for T in cliques(red,(1<<25)-1,4):
                if sum(deg[v] for v in T)<s:
                    cuts.add(tuple([B[i][j] for i,j in C(T,2) if B[i][j]!=-1]+
                                   [at(v,deg[v]+1) for v in T if at(v,deg[v]+1)!=-1]))
            for i,j in VP:
                if blue[i]>>j&1:
                    continue
                common=list(bits(red[i]&red[j]))
                if len(common)>12:
                    for R in C(common,13):
                        cuts.add(tuple(sorted({B[i][j]}|{B[v][w] for v in (i,j) for w in R} - {-1})))
                        break
            if cuts:
                counts["structural_cuts"]+=len(cuts)
                for c in cuts:
                    g.add_clause(list(c))
                continue
            counts["graphs_order_stage"]+=1
            excluded=False
            for S in sorted(sectors,key=len,reverse=True)+[list(V)]:
                ok,cert=check_order(S,blue,B)
                if ok is False:
                    g.add_clause(cert)
                    counts["order_core_"+str(len(S))]+=1
                    excluded=True
                    break
                if ok and len(S)==25:
                    reds=sum(all(not (blue[i]>>j&1) for i,j in C(T,2)) for T in C(cert,5))
                    aps=sum(all(blue[i]>>j&1 for i,j in ((a,f),(b,f),(b,x),(c,x),(c,d)))
                            for a,b,c,d,x,f in C(cert,6))
                    mask=sum(1<<k for k,(i,j) in enumerate(VP) if not (blue[cert[i]]>>cert[j]&1))
                    assert reds==aps==0
                    print("WITNESS red mask",hex(mask),"blue edges",e,"red K5 / ordered blue AP6",reds,aps,flush=True)
                    return "WITNESS"
            if not excluded:
                return "ORDER_UNKNOWN"
        return "ITERATION_LIMIT"

# Interleave s-strata and budgets so a solver cutoff is never mistaken for
# exhaustion. No global exclusion is based on unreplayed native-solver UNSAT.
buckets={s:[p for p in P if p[0]==s] for s in (26,27,28)}
for ps in buckets.values():
    ps.sort(key=lambda p:(-sum(x*y for x,y in zip(p[1],p[3])),p[1:]))
out=defaultdict(Counter)
counts=Counter()
records=[]
for idx in range(max(map(len,buckets.values()))):
    for s in (26,27,28):
        if idx>=len(buckets[s]):
            continue
        p=buckets[s][idx]
        for e in (89,90):
            if monotonic()-start>244:
                break
            result=run(p,e,counts)
            out[s,e][result]+=1
            if result=="UNSAT":
                records.append((s,e,p[1],p[2]))
            if result=="WITNESS":
                raise SystemExit
        if monotonic()-start>244:
            break
    if idx in (0,3,15,28,63) or monotonic()-start>244:
        print("through stratum index",idx,"outcomes",{k:dict(v) for k,v in out.items()},
              "events",dict(counts),"sec",round(monotonic()-start,1),flush=True)
    if monotonic()-start>244:
        break
print("final", {k:dict(v) for k,v in out.items()}, "events",dict(counts),
      "first 20 UNSAT profile IDs (not proof-replayed)",records[:20],
      "elapsed",round(monotonic()-start,2))
```
