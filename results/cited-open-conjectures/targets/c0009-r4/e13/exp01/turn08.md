```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Width-14 endpoint projection. Treat one exterior column as a two-color
# implication problem, without fixing any of the edges across the cut.
W = 14
V = range(W)
edges = list(combinations(V,2))
ends = list(combinations(range(5),2))
S = Solver(name="g4")
top = 0

def new():
    global top
    top += 1
    return top

def add(*a):
    S.add_clause(a)

X = {e:new() for e in edges}
def E(i,j): return X[min(i,j),max(i,j)]

def gate(a,b,disj):
    q = new()
    if disj:
        add(-q,a,b); add(q,-a); add(q,-b)
    else:
        add(-q,a); add(-q,b); add(q,-a,-b)
    return q

def total(A,cap):
    if len(A)<2: return A
    t=len(A)//2
    a,b=total(A[:t],cap),total(A[t:],cap)
    c=[new() for _ in range(min(cap,len(a)+len(b)))]
    for i in range(len(a)+1):
        for j in range(min(len(b),len(c)-i)+1):
            t=i+j
            if t:
                add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),c[t-1])
            if t<len(c):
                add(*([a[i]] if i<len(a) else []),*([b[j]] if j<len(b) else []),-c[t])
    return c

delta=[[new() for _ in range(8)] for v in V]
for d in delta:
    for a,b in zip(d,d[1:]): add(-b,a)
D=total(sum(delta,[]),9)
score=[total(delta[i]+[E(i,j) for j in V if i!=j],W+7) for i in V]
# For prefix vertex i, its exterior blue and red counts are respectively
# 25-score_i and (15-W)+score_i.
def alt(p):
    t=list(p)
    return [t.pop(-1 if k%2 else 0) for k in range(len(p))]

for p in combinations(V,5):
    add(*(-E(a,b) for a,b in zip(p,p[1:]+p[:1])))
for k in (9,10):
    for p in combinations(V,k):
        for t in ([p,p[::-1]] if k==10 else [p]):
            a=alt(t)
            add(*(E(i,j) for i,j in zip(a,a[1:])))
# Identity P9 in the first 14 extends by a red edge from its minimum
# to a new maximum (red degree >=14).

# F_ij means no exterior vertex can be blue to both i,j. G_ij means
# none can be red to both. Only implications that force these flags are
# needed. A red identity P8 starting at j forces G_ij for every i<j.
F={e:new() for e in edges}
G={e:new() for e in edges}
short={e:new() for e in edges}
for p in combinations(V,8):
    a=alt(p); g=[E(i,j) for i,j in zip(a,a[1:])]
    for i in range(a[0]): add(*g,G[i,a[0]])
for i,j in edges:
    mid=list(range(i+1,j))
    out=[z for z in V if z<i or z>j]
    for v in mid: add(-E(i,v),-E(v,j),short[i,j])
    for v,w in combinations(mid,2): add(-E(i,v),-E(v,w),-E(w,j),F[i,j])
    if not mid: continue
    for z in out: add(-F[i,j],-E(i,z),-E(j,z))
    for z,w in combinations(out,2):
        add(-short[i,j],-E(i,z),-E(j,z),-E(i,w),-E(j,w),-E(z,w))
    U=total([E(i,j)]*2+delta[i]+delta[j]+[E(a,z) for z in mid for a in (i,j)]
            +[gate(E(i,z),E(j,z),True) for z in out],W+10)
    add(-F[i,j],U[W+9])
    add(-short[i,j],U[W])

# For every seed literal (i,color), propagate forced colors in ALL
# exterior columns having that seed. No exterior ordering is assumed.
# Even a red seed has >=1 exterior occurrence since W=14.
# A blue seed has >=4 since red degree <=22.
forced={}
for i in V:
    for seed in (0,1): # 0 red, 1 blue
        r=[new() for v in V]; b=[new() for v in V]
        forced[i,seed]=r,b
        add((b if seed else r)[i])
        for z in V: add(-r[z],-b[z])
        for (u,v),f in F.items():
            add(-b[u],-f,r[v]); add(-b[v],-f,r[u])
            g=G[u,v]
            add(-r[u],-g,b[v]); add(-r[v],-g,b[u])
        # n_ge[k] is the condition that this seed has >=k exterior
        # occurrences. A missing threshold is handled as a constant.
        def n_ge(k):
            if seed:
                t=26-k
                if t<=0: return False
                if t>len(score[i]): return True
                return -score[i][t-1]
            t=k-(15-W)
            if t<=0: return True
            if t>len(score[i]): return False
            return score[i][t-1]
        def rule(k,*conclusion):
            q=n_ge(k)
            if q is False: return
            add(*([] if q is True else [-q]),*conclusion)
        for z in V:
            if z==i: continue
            for k in range(1,27):
                t=k-(15-W)
                if 1<=t<=len(score[z]): rule(k,-r[z],score[z][t-1])
                elif t>len(score[z]): rule(k,-r[z])
                t=26-k
                if 1<=t<=len(score[z]): rule(k,-b[z],-score[z][t-1])
                elif t<=0: rule(k,-b[z])

        K=total(r,5)
        ranks=[new() for _ in range(3)] # ranks[p-1] means <=p red cliques
        for z in V: add(-b[z],ranks[2])
        for u,v in edges:
            add(-b[u],-b[v],-E(u,v),ranks[1])
            add(-b[u],-b[v],-short[u,v],ranks[0])
        # If X has k red-complete prefix vertices, reserve its k largest
        # members. A red clique of size 10-2k in the remainder completes a
        # reflected P10: interleave the reserved vertices with the k prefix
        # vertices, then append the clique starting at its largest vertex.
        # With five red-complete vertices a separated red K5,5 suffices.
        # A forced common blue contact, blue edge, or blue 2-path in the
        # prefix gives respectively 3,2,1 red levels in X, by C5 avoidance.
        rule(5,-K[4])
        rule(9,-K[3]) # even without a blue contact, five form a red pair or blue K5
        for p in (1,2,3):
            rule(9*p+1,-ranks[p-1])
            for k in range(1,5):
                cap=k+(9-2*k)*p
                rule(cap+1,-K[k-1],-ranks[p-1])

# For two BLUE seeds the exterior intersection is red-complete to the
# union of their forced-red sets. A lower bound on its size suffices.
for i,j in edges:
    ri,bi=forced[i,1]; rj,bj=forced[j,1]
    K=total([gate(a,b,True) for a,b in zip(ri,rj)],5)
    T=total(score[i]+score[j],W+10)
    # |X| >= W+10-score_i-score_j.
    for p,g in ((3,None),(2,E(i,j)),(1,short[i,j])):
        for k in range(6):
            cap=(4 if k==5 else k+(9-2*k)*p)
            t=W+10-cap
            if t<=0: continue
            add(*([-g] if g is not None else []),*([-K[k-1]] if k else []),T[t-1])

words=["OOOOOOOO","IIIIIIII","OOOOIIII","IIIIOOOO","OIOIOIOI","IOIOIOIO",
       "OOIIOOII","IIOOIIOO"]
keys=[(w,o) for w in words for o in (0,1)]
def holes(word,ori,m=None):
    sym=m is None
    blocked=set() if sym else {e for k,e in enumerate(ends) if m>>k&1}
    live={e:(-X[e] if sym else True) for e in edges if e not in blocked}
    lo,span,no,ni=0,1,0,0
    hh=[]; cost=0
    for move in word:
        inn=move=='I'
        col=((ni&1)^ori) if inn else (1^(no&1)^ori)
        if not inn and not col:
            no+=1; continue
        nx={}
        for v in range(lo+span if col else lo,W):
            group=([(u,v) for u in range(lo,v-span+1)] if col else
                   [(v,u) for u in range(v+span,W)])
            if not (bool(col)^inn): group.reverse()
            seen=None
            for e in group:
                q=live.get(e)
                if q is None: continue
                if seen is not None: nx[e]=gate(q,seen,False) if sym else True
                seen=(q if seen is None else gate(q,seen,True)) if sym else True
            if col:
                if seen is None: cost+=1
                elif sym: hh.append(-seen)
        live=nx
        if inn: ni+=1; span+=1
        else: no+=1; lo+=col
    if not sym: return cost
    assert cost==0
    return total(hh,5)
H=[holes(w,o) for w,o in keys]
masks=[m for m in range(1024) if m.bit_count()<=4]
maskasm={m:[X[e] if m>>k&1 else -X[e] for k,e in enumerate(ends)] for m in masks}
base={m:tuple(holes(w,1-o,m) for w,o in keys) for m in masks}

@lru_cache(None)
def md(m):
    B={e for k,e in enumerate(ends) if m>>k&1}
    deg=[sum(i in e for e in B) for i in range(5)]
    req=[]
    for i,j in ends:
        inside=range(i+1,j)
        short=any((i,v) in B and (v,j) in B for v in inside)
        long=any((i,v) in B and (v,w) in B and (w,j) in B
                 for v,w in combinations(inside,2))
        if not(short or long): continue
        out=[z for z in range(5) if (z<i or z>j) and
             tuple(sorted((i,z))) in B and tuple(sorted((j,z))) in B]
        if (long and out) or any(e in B for e in combinations(out,2)): return 9
        req.append((i,j,15-deg[i]-deg[j]-(0 if long else 9-len(out))))
    @lru_cache(None)
    def f(d):
        gap,i,j=max(((k-d[i]-d[j],i,j) for i,j,k in req),default=(0,0,0))
        if gap<=0: return sum(d)
        if sum(d)+gap>8: return 9
        best=9
        for a in range(gap+1):
            t=list(d); t[i]+=a; t[j]+=gap-a
            best=min(best,f(tuple(t)))
            if best==sum(d)+gap: break
        return best
    return f((0,)*5)

cache={}
def test(s,m,r):
    b=8-2*s-md(r)
    caps=tuple(s-k for k in base[r])
    if b<0 or min(caps)<0: return False
    key=m,b,caps
    if key not in cache:
        S.conf_budget(550)
        cache[key]=S.solve_limited(assumptions=maskasm[m]+[-D[b]]+
                                    [-u[k] for u,k in zip(H,caps)])
    return cache[key]

print("width,variables,clauses:",W,top,S.nof_clauses(),flush=True)
start=monotonic()
for s,h in [(4,4),(4,3),(3,3),(2,2),(4,2),(3,2),(0,0),(1,1),
            (1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]:
    ps=[(l,r) for l in masks for r in masks if l<=r and l.bit_count()+r.bit_count()==h]
    cnt=Counter(); ex=[]
    for l,r in ps:
        if monotonic()-start>242:
            print("PARTIAL",s,h,len(ps),dict(cnt),"examples",ex[:18],flush=True)
            raise SystemExit
        if md(l)+md(r)>8-2*s: cnt["width5-excluded"]+=1; continue
        a=test(s,r,l)
        b=True if a is False else test(s,l,r)
        if a is False or b is False:
            cnt["closure-excluded-after-width5"]+=1; ex.append((l,r))
        elif a is None or b is None: cnt["budget-unknown"]+=1
        else: cnt["both-local-projections-SAT"]+=1
    print(s,h,len(ps),dict(cnt),"examples",ex[:18],"cached calls",len(cache),flush=True)
```
