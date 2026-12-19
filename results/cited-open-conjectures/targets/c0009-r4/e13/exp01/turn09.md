```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Ordered exterior projection at each end. For each seed neighborhood X,
# keep the colors forced on its bottom |X|-t exterior vertices, t=0,...,4.
# The discarded vertices can supply the large vertices of an outer red path.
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

delta=[[new() for _ in range(8)] for _ in V]
for d in delta:
    for a,b in zip(d,d[1:]): add(-b,a)
D=total(sum(delta,[]),9)
score=[total(delta[i]+[E(i,j) for j in V if i!=j],W+7) for i in V]

for p in combinations(V,5):
    add(*(-E(a,b) for a,b in zip(p,p[1:]+p[:1])))

# A[i,k] is forced whenever there is a red identity P_k with minimum i.
# On an edge (i,j), shrinking an interval alternately changes its left
# and right endpoint. Both orientations of P10 remain forbidden.
T={(i,j,2,d):-E(i,j) for i,j in edges for d in (0,1)}
A={}
for k in range(2,11):
    for i,j in edges:
        if j-i<k-1: continue
        for d in (0,1):
            if k>2:
                q=new()
                T[i,j,k,d]=q
                for u in range(i+1,j):
                    p=T.get((u,j,k-1,1)) if d==0 else T.get((i,u,k-1,0))
                    if p is not None: add(E(i,j),-p,q)
            q=T[i,j,k,d]
            if k==10 or (k==9 and d==0): add(-q)
            if d==0 and k<=8:
                if (i,k) not in A: A[i,k]=new()
                add(-q,A[i,k])

# A blue 3-edge subpath forbids a common exterior blue contact; a
# 2-edge subpath makes the complementary common contacts a red clique.
F={e:new() for e in edges}
B2={e:new() for e in edges}
for i,j in edges:
    mid=list(range(i+1,j))
    out=[z for z in V if z<i or z>j]
    for v in mid: add(-E(i,v),-E(v,j),B2[i,j])
    for v,w in combinations(mid,2): add(-E(i,v),-E(v,w),-E(w,j),F[i,j])
    if not mid: continue
    for z in out: add(-F[i,j],-E(i,z),-E(j,z))
    for z,w in combinations(out,2):
        add(-B2[i,j],-E(i,z),-E(j,z),-E(i,w),-E(j,w),-E(z,w))
    U=total([E(i,j)]*2+delta[i]+delta[j]+[E(a,z) for z in mid for a in (i,j)]
            +[gate(E(i,z),E(j,z),True) for z in out],W+10)
    add(-F[i,j],U[W+9])
    add(-B2[i,j],U[W])

def seedrule(i,c,k,*conclusion):
    # |X| = 25-score_i for a blue seed, 15-W+score_i for red.
    t=26-k if c else k-(15-W)
    if c:
        if t<=0: return
        guard=[] if t>len(score[i]) else [score[i][t-1]]
    else:
        if t>len(score[i]): return
        guard=[] if t<=0 else [-score[i][t-1]]
    add(*guard,*conclusion)

def prefixcounts(xs):
    # Unary lower bounds, only forward implications are needed.
    out=[[]]
    for x in xs:
        a=out[-1]
        b=[new() for _ in range(min(len(a)+1,5))]
        add(-x,b[0])
        for k,q in enumerate(a):
            add(-q,b[k])
            if k+1<len(b): add(-q,-x,b[k+1])
        out.append(b)
    return out

first={}
for i in V:
    for c in (0,1):
        colors=[([new() for _ in V],[new() for _ in V]) for t in range(5)]
        first[i,c]=colors[0]
        add(colors[0][c][i])
        for t,(r,b) in enumerate(colors):
            for j in V:
                if t:
                    add(-colors[t-1][0][j],r[j])
                    add(-colors[t-1][1][j],b[j])
                seedrule(i,c,t+1,-r[j],-b[j])
            for (u,v),f in F.items():
                add(-b[u],-f,r[v]); add(-b[v],-f,r[u])
                if (v,8) in A:
                    add(-r[u],-A[v,8],b[v])
                    add(-r[v],-A[v,8],b[u])
                if (v,7) in A and t<4:
                    # At most ONE common red exterior contact, necessarily
                    # the largest red exterior contact of u. Either seed
                    # direction therefore loses at most its last element
                    # if all seed elements are red to u. The reverse
                    # implication needs only a size loss, NOT an order
                    # claim, so we do not impose it on the bottom segment.
                    add(-r[u],-A[v,7],colors[t+1][1][v])
            pc=prefixcounts(r)
            for j in V:
                for k in range(1,9):
                    if k>1 and (j,k) not in A: continue
                    L=10-k
                    earlier=L//2
                    discard=(L+1)//2-1
                    if earlier>len(pc[j]) or t+discard>4: continue
                    # If y in the untrimmed bottom is red to j, reserve
                    # discard larger seed elements. Together with the
                    # earlier red-complete prefix vertices and a P_k at j
                    # this supplies exactly 10 vertices in the specified
                    # alternating order (reflected when L is odd).
                    add(-pc[j][earlier-1],*([-A[j,k]] if k>1 else []),
                        colors[t+discard][1][j])
            for j in V:
                if j==i: continue
                for n in range(1,27-t):
                    z=n-(15-W)
                    if 1<=z<=len(score[j]): seedrule(i,c,n+t,-r[j],score[j][z-1])
                    elif z>len(score[j]): seedrule(i,c,n+t,-r[j])
                    z=26-n
                    if 1<=z<=len(score[j]): seedrule(i,c,n+t,-b[j],-score[j][z-1])
                    elif z<=0: seedrule(i,c,n+t,-b[j])
            rk=[new() for _ in range(3)]
            for z in V: add(-b[z],rk[2])
            for u,v in edges:
                add(-b[u],-b[v],-E(u,v),rk[1])
                add(-b[u],-b[v],-B2[u,v],rk[0])
            K=pc[-1]
            seedrule(i,c,5+t,-K[4])
            seedrule(i,c,9+t,-K[3])
            for p in (1,2,3):
                seedrule(i,c,9*p+1+t,-rk[p-1])
                for k in range(1,5):
                    seedrule(i,c,k+(9-2*k)*p+1+t,-K[k-1],-rk[p-1])

for i,j in edges:
    ri,bi=first[i,1]; rj,bj=first[j,1]
    K=total([gate(a,b,True) for a,b in zip(ri,rj)],5)
    T2=total(score[i]+score[j],W+10)
    for p,g in ((3,None),(2,E(i,j)),(1,B2[i,j])):
        for k in range(6):
            cap=4 if k==5 else k+(9-2*k)*p
            t=W+10-cap
            if t>0: add(*([-g] if g is not None else []),*([-K[k-1]] if k else []),T2[t-1])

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
        S.conf_budget(650)
        cache[key]=S.solve_limited(assumptions=maskasm[m]+[-D[b]]+
                                    [-u[k] for u,k in zip(H,caps)])
    return cache[key]

print("prefix,variables,clauses:",W,top,S.nof_clauses(),flush=True)
start=monotonic()
for s,h in [(0,0),(1,1),(2,2),(3,3),(4,4),(4,3),(3,2),(4,2),
            (1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]:
    ps=[(l,r) for l in masks for r in masks if l<=r and l.bit_count()+r.bit_count()==h]
    cnt=Counter(); ex=[]; openpairs=[]
    for l,r in ps:
        if monotonic()-start>244:
            print("PARTIAL",s,h,len(ps),dict(cnt),"examples",ex[:18],flush=True)
            raise SystemExit
        if md(l)+md(r)>8-2*s: cnt["width5-excluded"]+=1; continue
        a=test(s,r,l)
        b=True if a is False else test(s,l,r)
        if a is False or b is False:
            cnt["ordered-closure-excluded-after-width5"]+=1; ex.append((l,r))
        elif a is None or b is None: cnt["budget-unknown"]+=1; openpairs.append((l,r))
        else: cnt["both-local-projections-SAT"]+=1; openpairs.append((l,r))
    print(s,h,len(ps),dict(cnt),"excluded examples",ex[:12],
          "open examples",openpairs[:12],flush=True)
```
