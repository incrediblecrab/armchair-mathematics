```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
from random import Random
from pysat.solvers import Cadical195
from pysat.card import CardEnc, EncType

W = 10

# U[t] is a proved upper bound on the number of vertices needed
# to force a blue-independent t-set in an AP4-free ordered graph.
# Every induced subgraph is the union of two forests: assign each edge
# to the leftmost edge of its row if possible, otherwise to the topmost
# edge of its column. Thus some vertex has degree <=3. Taking that
# vertex and removing its closed neighborhood gives U[t+1] <= U[t]+4.
U = [0, 1, 4]
for t in range(3, 10):
    U.append(U[-1]+4)

def residual_lemma(t, n, seconds):
    ij = {e:i+1 for i,e in enumerate(combinations(range(n),2))}
    top = len(ij)
    clauses = [[-ij[a,d],-ij[b,d],-ij[b,c]]
               for a,b,c,d in combinations(range(n),4)]
    clauses.extend([ij[e] for e in combinations(T,2)]
                   for T in combinations(range(n),t))
    delta = n-U[t-1]+1
    if delta > 0:
        for i in range(n):
            cnf = CardEnc.atleast([v for e,v in ij.items() if i in e],
                                  delta, top_id=top, encoding=EncType.seqcounter)
            top = max(top,cnf.nv)
            clauses.extend(cnf.clauses)
    with Cadical195(bootstrap_with=clauses) as sl:
        deadline = monotonic()+seconds
        while monotonic()<deadline:
            sl.conf_budget(3000)
            result = sl.solve_limited()
            if result is not None:
                return not result
    return False

# These are pruning lemmas, not assumptions about tabulated Ramsey values.
for t,n,seconds in [(4,11,3),(6,18,8)]:
    if residual_lemma(t,n,seconds):
        U[t] = min(U[t],n)
        for q in range(t+1,len(U)):
            U[q] = min(U[q],U[q-1]+4)
print("certified residual bounds U[1..9]:",U[1:],flush=True)

def search(n,k,p,seconds=61):
    start = monotonic()
    rng = Random(n*100+p)
    def x(i,j):
        return 1+(i%p)*W+j-i-1 if j-i<=W else 0
    E = {(i,j):x(i,j) for i,j in combinations(range(n),2)}
    full = (1<<n)-1
    ap = {tuple(sorted((-x(a,d),-x(b,d),-x(b,c))))
          for a,b,c,d in combinations(range(n),4) if d-a<=W}
    sat = Cadical195(bootstrap_with=sorted(ap))
    top = p*W
    def fresh():
        nonlocal top
        top += 1
        return top
    TRUE = fresh()
    sat.add_clause([TRUE])
    @lru_cache(None)
    def any_blue(vs):
        if not vs: return -TRUE
        if len(vs)==1: return vs[0]
        g = fresh()
        sat.add_clause([-g,*vs])
        return g
    def edgevars(S):
        return tuple(sorted({E[i,j] for i,j in combinations(S,2)}-{0}))

    # One-way monotone threshold circuit. A forced positive output
    # requires actual blue literals covering at least the specified weight.
    @lru_cache(None)
    def threshold(items,t):
        if t<=0: return TRUE
        if sum(w for _,w in items)<t: return -TRUE
        (v,w),tail = items[0],items[1:]
        hi,lo = threshold(tail,t-w),threshold(tail,t)
        if hi==lo: return hi
        if hi==TRUE and lo==-TRUE: return v
        g = fresh()
        if hi!=TRUE: sat.add_clause([-g,hi])
        if lo==-TRUE: sat.add_clause([-g,v])
        else: sat.add_clause([-g,v,lo])
        return g
    def weighted(terms,t):
        items = tuple(sorted(Counter(terms).items(),key=lambda z:(-z[1],z[0])))
        return threshold(items,t)

    # Explicit row and column ownership; sum of all possible owners <=2p.
    owners = {}
    for r in range(p):
        for s in range(1,W+1):
            v = r*W+s
            g = fresh()
            owners[r,s] = g
            # g selects row ownership; a blue edge not so owned must
            # have the greatest span in its column.
            for h in range(1,s):
                sat.add_clause([-v,-g,-(r*W+h)])
            for h in range(s+1,W+1):
                sat.add_clause([-v,g,-(((r+s-h)%p)*W+h)])
    def turan_edges(m,a):
        q,r=divmod(m,a)
        return a*q*(q-1)//2+r*q
    sat.add_clause([weighted([v for v in E.values() if v],
                             turan_edges(n,k-1))])

    # If S is independent, its uncovered complement must have fewer than
    # U[k-|S|] vertices. These constraints see repeated low-degree rows
    # even before the solver has assigned a particular red clique.
    installed=set()
    def cover(S):
        S=tuple(sorted(S))
        if S in installed: return
        installed.add(S)
        ss=set(S)
        need=n-len(S)-U[k-len(S)]+1
        if need<=0:return
        terms=[]
        for j in range(n):
            if j in ss:continue
            vs=tuple(sorted({E[min(i,j),max(i,j)] for i in S}-{0}))
            if vs:terms.append(any_blue(vs))
        sat.add_clause([*edgevars(S),weighted(terms,need)])
    for i in range(n):
        cover((i,))
    for r in range(p):
        T=list(range(r,n,p))
        for s in range(2,len(T)+1):
            for S in combinations(T,s): cover(S)
    for r,h in combinations(range(p),2):
        T=[i for i in range(n) if i%p in (r,h)]
        for s in range(max(2,len(T)-2),min(k-1,len(T))+1):
            for S in combinations(T,s):cover(S)

    # Seed with short, actual k-set cuts on at most three residues.
    cuts=set()
    for rr in combinations(range(p),3):
        T=[i for i in range(n) if i%p in rr]
        batch=sorted({edgevars(S) for S in combinations(T,k)},key=lambda q:(len(q),q))
        kept=[]
        for vs in batch:
            mask=sum(1<<(v-1) for v in vs)
            if not any((z & mask)==z for z in kept):
                kept.append(mask)
                if vs not in cuts:
                    cuts.add(vs);sat.add_clause(vs)

    def verify(rows):
        def blue(i,j):
            return j-i<=W and bool(rows[i%p] & (1<<(j-i-1)))
        ap4=sum(blue(a,d) and blue(b,d) and blue(b,c)
                for a,b,c,d in combinations(range(n),4))
        adj=[sum(1<<j for j in range(n) if j!=i and blue(min(i,j),max(i,j)))
             for i in range(n)]
        @lru_cache(None)
        def mis(V):
            if not V:return 0
            b=V & -V
            R=V^b
            return max(mis(R),b|mis(R & ~adj[b.bit_length()-1]),key=int.bit_count)
        S=mis(full)
        return ap4,S

    # Last-W-bit dynamic program, storing a maximizing witness at each state.
    def window_mis(rows):
        dp={0:0}
        for j in range(n):
            forbidden=sum(1<<(s-1) for s in range(1,min(W,j)+1)
                          if rows[(j-s)%p] & (1<<(s-1)))
            nd={}
            for state,S in dp.items():
                m=(state<<1)&((1<<W)-1)
                if m not in nd or S.bit_count()>nd[m].bit_count():nd[m]=S
                if not state & forbidden:
                    T=S|(1<<j)
                    if m+1 not in nd or T.bit_count()>nd[m+1].bit_count():nd[m+1]=T
            dp=nd
        return max(dp.values(),key=int.bit_count)

    count=0;best=n+1;bestrows=None;status='TIME LIMIT'
    while monotonic()-start<seconds:
        sat.conf_budget(2000)
        res=sat.solve_limited()
        if res is None:continue
        if not res:
            status='UNSAT';break
        count+=1
        model=set(sat.get_model())
        rows=[sum(1<<(s-1) for s in range(1,W+1) if r*W+s in model)
              for r in range(p)]
        m=window_mis(rows)
        S=[i for i in range(n) if m>>i&1]
        if len(S)<best:
            best=len(S);bestrows=rows
        if len(S)<k:
            status='COUNTEREXAMPLE';break
        if comb(len(S),k)<=100:
            samples=list(combinations(S,k))
        else:
            samples=[tuple(sorted(rng.sample(S,k))) for _ in range(100)]
        for T in samples:
            for d in range(-T[0], min(p-T[0],n-T[-1])):
                vs=edgevars(tuple(i+d for i in T))
                if vs not in cuts:cuts.add(vs);sat.add_clause(vs)
        for size in (k-2,k-3):
            for _ in range(2):cover(rng.sample(S,size))
    print((n,k,p),status,"models",count,"k-set clauses",len(cuts),
          "cover sets",len(installed),"seconds",round(monotonic()-start,1),flush=True)
    if bestrows is not None:
        ap4,m=verify(bestrows)
        assert ap4==0 and m.bit_count()==best
        print("verified AP4",ap4,"alpha",best,"rows",bestrows,
              "red clique (0-based)",[i for i in range(n) if m>>i&1],flush=True)
    sat.delete()
    threshold.cache_clear()
    any_blue.cache_clear()

for n,k,p in [(25,8,7),(25,8,8),(29,9,7),(29,9,8)]:
    search(n,k,p)
```
