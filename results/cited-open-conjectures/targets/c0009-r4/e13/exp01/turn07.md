```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Exact joint incidence projection. Retain all colors in a prefix and from
# the prefix to every other vertex. The exterior columns may be sorted in
# this relaxation: none of its constraints uses their relative order.
W, N = 10, 40
tail = range(W,N)
P = IDPool()
S = Solver(name='g4')
def var(): return P.id()
def add(*a): S.add_clause(a)
def cnf(form):
    for c in form.clauses: S.add_clause(c)
def atmost(a,k):
    if k<len(a): cnf(CardEnc.atmost(a,k,vpool=P,encoding=EncType.seqcounter))
def AND(a,b):
    z=var(); add(-z,a); add(-z,b); add(z,-a,-b); return z
def OR(a,b):
    z=var(); add(z,-a); add(z,-b); add(-z,a,b); return z

x={(i,j):var() for i in range(W) for j in range(i+1,N)}
def E(i,j): return x[min(i,j),max(i,j)]
D=[[var() for _ in range(8)] for _ in range(W)]
for i in range(W):
    for a,b in zip(D[i],D[i][1:]): add(-b,a)
    cnf(CardEnc.equals([E(i,j) for j in range(N) if i!=j]+D[i],
                       25,vpool=P,encoding=EncType.totalizer))
budgets=[var() for _ in range(9)]
for d,b in enumerate(budgets):
    f=CardEnc.atmost(sum(D,[]),d,vpool=P,encoding=EncType.seqcounter)
    for c in f.clauses: add(-b,*c)

# Lexicographically nonincreasing outside contact vectors.
for a,b in zip(tail,range(W+1,N)):
    equal=None
    for v in range(W):
        l,r=E(v,a),E(v,b)
        guard=[] if equal is None else [-equal]
        add(*guard,l,-r)
        if v+1<W:
            q=var()
            add(*guard,-l,-r,q); add(*guard,l,r,q)
            equal=q

core=list(range(W))
ends=list(combinations(range(5),2))
es=list(combinations(core,2))
for p in combinations(core,5):
    add(*(-E(a,b) for a,b in zip(p,p[1:]+p[:1])))

# A red identity P9 in this prefix can always be extended by a larger
# red neighbor of its minimum (red degree >=14). For a red identity P8
# with minimum j, an earlier i cannot share an exterior RED neighbor
# with j: i, exterior, j, ... would be an identity P10.
def alt(p):
    t=list(p)
    return [t.pop(-1 if k%2 else 0) for k in range(len(p))]
rr={}
for i,j in es:
    rr[i,j]=var()
    for z in tail: add(-rr[i,j],E(i,z),E(j,z))
for p in combinations(core,9):
    a=alt(p); add(*(E(i,j) for i,j in zip(a,a[1:])))
for p in combinations(core,8):
    a=alt(p); g=[E(i,j) for i,j in zip(a,a[1:])]
    for i in range(a[0]): add(*g,rr[i,a[0]])
for p in combinations(core,10):
    a=alt(tuple(reversed(p))); add(*(E(i,j) for i,j in zip(a,a[1:])))

# A core blue 2-path/3-path imposes a capacity of 9/0 on common
# complementary neighbors. Count the SAME exterior incidence columns for
# all pairs; individual intersection inequalities need not be jointly realizable.
for i,j in es:
    mid=list(range(i+1,j))
    if not mid: continue
    ext=[z for z in range(N) if z<i or z>j]
    both={z:AND(E(i,z),E(j,z)) for z in ext}
    p2,p3=var(),var()
    for v in mid: add(-E(i,v),-E(v,j),p2)
    for v,w in combinations(mid,2): add(-E(i,v),-E(v,w),-E(w,j),p3)
    for q in both.values(): add(-p3,-q)
    f=CardEnc.atmost(list(both.values()),9,vpool=P,encoding=EncType.seqcounter)
    for c in f.clauses: add(-p2,*c)
    for z,w in combinations(ext,2):
        if z<W: add(-p2,-both[z],-both[w],-E(z,w))

# For every core anchor v, all blue neighbors in cyclic order after v
# admit ranks 1,2,3 increasing along blue edges. Each rank is a red
# clique (capacity nine). Use all known edges; never presume an edge
# between two exterior vertices is blue. Since exterior vertices form one
# uninterrupted run, this condition respects the column permutation above.
for v in core:
    order=list(range(v+1,N))+list(range(v))
    ranks={}
    for z in order:
        q=[var() for _ in range(3)]
        ranks[z]=q
        add(-E(v,z),*q)
        for t in q: add(-t,E(v,z))
        for a,b in combinations(q,2): add(-a,-b)
    for k in range(3): atmost([ranks[z][k] for z in order],9)
    for i,j in combinations(order,2):
        if min(i,j)>=W: continue
        for a in range(3):
            for b in range(a+1):
                add(-E(i,j),-ranks[i][a],-ranks[j][b])

# Necessary hole budgets on a prefix. A farthest-row peel can be
# optimistically absorbed beyond the prefix; a nearest-row peel cannot
# skip a live prefix edge. Count only larger-endpoint slots here.
words=['OOOOOOOO','IIIIIIII','IIIIIOOO','OOOIIIII','OIOIOIOI','IOIOIOIO',
       'OOIIOOII','IIOOIIOO']
keys=[(w,o) for w in words for o in (0,1)]
def holes(word,ori,mask=None):
    sym=mask is None
    blocked=set() if sym else {e for k,e in enumerate(ends) if mask>>k&1}
    live={e:(-x[e] if sym else True) for e in es if e not in blocked}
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
                if seen is not None: nx[e]=AND(q,seen) if sym else True
                seen=(q if seen is None else OR(seen,q)) if sym else True
            if col:
                if seen is None: cost+=1
                elif sym: hh.append(-seen)
        live=nx
        if inn: ni+=1; span+=1
        else: no+=1; lo+=col
    if not sym: return cost
    flags=[]
    for k in range(5):
        a=var(); flags.append(a)
        for c in CardEnc.atmost(hh,k,vpool=P,encoding=EncType.seqcounter).clauses:
            add(-a,*c)
    assert cost==0
    return flags
H=[holes(w,o) for w,o in keys]
masks=[m for m in range(1024) if m.bit_count()<=4]
base={m:tuple(holes(w,1-o,m) for w,o in keys) for m in masks}
maskasm={m:[x[e] if m>>k&1 else -x[e] for k,e in enumerate(ends)] for m in masks}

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
    if min(caps)<0 or b<0: return False
    key=(m,b,caps)
    if key not in cache:
        S.conf_budget(550)
        cache[key]=S.solve_limited(assumptions=maskasm[m]+[budgets[b]]+
                                    [u[k] for u,k in zip(H,caps)])
    return cache[key]

print("prefix,vars,clauses:",W,P.top,S.nof_clauses(),flush=True)
start=monotonic()
# First cover the very small branches and the previously unexcluded slack
# branches. A SAT projection is NOT a SAT coloring on 40 vertices.
for s,h in [(0,0),(1,1),(2,2),(4,2),(3,2),(4,3),(3,3),(4,4),
            (1,0),(2,0),(2,1),(3,0),(3,1),(4,0),(4,1)]:
    pairs=[(l,r) for l in masks for r in masks if l<=r and
           l.bit_count()+r.bit_count()==h]
    cnt=Counter(); ex=[]
    for l,r in pairs:
        if monotonic()-start>245:
            print("PARTIAL",s,h,len(pairs),dict(cnt),"examples",ex[:18],
                  "cached calls",len(cache),flush=True)
            raise SystemExit
        if md(l)+md(r)>8-2*s: cnt["width5-excluded"]+=1; continue
        a=test(s,r,l)
        b=True if a is False else test(s,l,r)
        if a is False or b is False:
            cnt["incidence-excluded"]+=1; ex.append((l,r))
        elif a is None or b is None: cnt["budget-unknown"]+=1
        else: cnt["both-projections-SAT"]+=1
    print(s,h,len(pairs),dict(cnt),"examples",ex[:18],"cached calls",len(cache),flush=True)
```
