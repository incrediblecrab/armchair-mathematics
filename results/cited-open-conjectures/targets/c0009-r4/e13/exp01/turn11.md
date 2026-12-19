```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Every blue neighborhood, read cyclically after its anchor, splits into
# three increasing-path levels. Each level is a red clique of size <=9.
# Keep the entire exterior part of EVERY level, including its internal
# linear order and its individual contacts to the prefix. Do not prescribe
# the order between different levels or any edges to the opposite block.
W, N, anchor = 12, 40, 0
V = range(W)
es = list(combinations(V, 2))
ends = list(combinations(range(5), 2))
S = Solver(name="g4")
top = 0

def new():
    global top
    top += 1
    return top

def add(*a):
    S.add_clause(a)

def gate(a,b,disj):
    q = new()
    if disj:
        add(q,-a); add(q,-b); add(-q,a,b)
    else:
        add(-q,a); add(-q,b); add(q,-a,-b)
    return q

def total(a,cap):
    if len(a)<2: return a
    k=len(a)//2
    l,r=total(a[:k],cap),total(a[k:],cap)
    c=[new() for _ in range(min(cap,len(l)+len(r)))]
    for i in range(len(l)+1):
        for j in range(min(len(r),len(c)-i)+1):
            t=i+j
            if t:
                add(*([-l[i-1]] if i else []),*([-r[j-1]] if j else []),c[t-1])
            if t<len(c):
                add(*([l[i]] if i<len(l) else []),*([r[j]] if j<len(r) else []),-c[t])
    return c

X={e:new() for e in es}
def E(i,j): return X[min(i,j),max(i,j)]

delta=[[new() for _ in range(8)] for _ in V]
for d in delta:
    for a,b in zip(d,d[1:]): add(-b,a)
D=total(sum(delta,[]),9)
R={e:-x for e,x in X.items()}

# Three lists of real, distinct exterior vertices of N_B(anchor).
# Inactive trailing slots are not vertices: neither color is present.
on=[[new() for _ in range(9)] for r in range(3)]
blue=[[[new() for t in range(9)] for i in V] for r in range(3)]
red=[[[] for i in V] for r in range(3)]
rank={i:[new() for _ in range(3)] for i in V if i!=anchor}
for i,rs in rank.items():
    add(-E(anchor,i),*rs)
    for a in rs: add(-a,E(anchor,i))
    for a,b in combinations(rs,2): add(-a,-b)
for r in range(3):
    for a,b in zip(on[r],on[r][1:]): add(-b,a)
    cap=total(on[r]+[z[r] for z in rank.values()],10)
    add(-cap[9])
    for i in V:
        for t,y in enumerate(blue[r][i]):
            add(-y,on[r][t])
            if i==anchor: add(-on[r][t],y)
            red[r][i].append(gate(on[r][t],-y,False))
            if i!=anchor:
                for k in range(3):
                    # Exterior follows all i>anchor and precedes i<anchor
                    # in the cyclic neighborhood order.
                    if (i>anchor and k>=r) or (i<anchor and r>=k):
                        add(-rank[i][k],-y)
order=list(range(anchor+1,W))+list(range(anchor))
for i,j in combinations(order,2):
    for k in range(3):
        for l in range(k+1): add(-E(i,j),-rank[i][k],-rank[j][l])

for i in V:
    bc=[E(i,j) for j in V if j!=i]+[y for r in range(3) for y in blue[r][i]]
    u=total(bc+delta[i],26)
    add(-u[25])
    if i==anchor: add(u[24])
    # Red degree <=14+delta, written as red degree + (8-delta) <=22.
    rc=[-E(i,j) for j in V if j!=i]+[y for r in range(3) for y in red[r][i]]
    add(-total(rc+[-x for x in delta[i]],23)[22])

# A bin vertex already has all the other members of its bin as red
# neighbors. Charge even its minimum forced deficit to the SAME budget.
bin_extra=[]
for r in range(3):
    for t in range(9):
        u=total(on[r]+[red[r][i][t] for i in V],24)
        # When active, this sum counts itself once. Red degree is >= u-1.
        for bit in u[15:23]:
            bin_extra.append(gate(on[r][t],bit,False))
Dall=total(sum(delta,[])+bin_extra,9)

# Exact path propagation on each prefix + single ordered red clique.
# For d=0 the next edge retains j, for d=1 it retains i.
def alt_forbid(RR,n):
    prev={(i,j,d):q for (i,j),q in RR.items() for d in (0,1)}
    for k in range(3,11):
        nxt={}
        for i,j in combinations(range(n),2):
            if j-i<k-1: continue
            for d in (0,1):
                q=new()
                nxt[i,j,d]=q
                for z in range(i+1,j):
                    p=prev.get((z,j,1) if d==0 else (i,z,0))
                    if p is not None: add(-RR[i,j],-p,q)
                if k==10 or (d==0 and k==9 and j<W): add(-q)
        prev=nxt
for r in range(3):
    RR=dict(R)
    for t in range(9):
        for i in V: RR[i,W+t]=red[r][i][t]
        for z in range(t): RR[W+z,W+t]=on[r][t]
    alt_forbid(RR,W+9)

for p in combinations(V,5):
    add(*(-E(i,j) for i,j in zip(p,p[1:]+p[:1])))
for i,j in es:
    mid=list(range(i+1,j))
    if not mid: continue
    short,long=new(),new()
    for v in mid: add(-E(i,v),-E(v,j),short)
    for v,w in combinations(mid,2): add(-E(i,v),-E(v,w),-E(w,j),long)
    ext=[z for z in V if z<i or z>j]
    common=[gate(E(i,z),E(j,z),False) for z in ext]
    for r in range(3):
        for t in range(9):
            c=gate(blue[r][i][t],blue[r][j][t],False)
            for z,k in zip(ext,common[:len(ext)]):
                add(-short,-c,-k,-blue[r][z][t])
            common.append(c)
    for c in common: add(-long,-c)
    add(-short,-total(common,10)[9])
    # Include the 40-W vertices even when they are NOT neighbors of the
    # anchor via the degree-sum bound on their pairwise intersection.
    U=total([E(i,j)]*2+delta[i]+delta[j]+[E(v,z) for z in mid for v in (i,j)]
            +[gate(E(i,z),E(j,z),True) for z in ext],W+10)
    add(-short,U[W]); add(-long,U[W+9])

# Both outer peeling starts, and selected inner/outer interleavings.
# Count prefix column holes; opposite wing reflected holes are disjoint.
words=["OOOOOOOO","IIIIIIII","OOOOIIII","IIIIOOOO","OIOIOIOI","IOIOIOIO"]
keys=[(w,o) for w in words for o in (0,1)]
def holes(w,o,m=None):
    sym=m is None
    blocked=set() if sym else {e for k,e in enumerate(ends) if m>>k&1}
    live={e:(R[e] if sym else True) for e in es if e not in blocked}
    lo,sp,no,ni=0,1,0,0
    hh=[]; cost=0
    for move in w:
        inn=move=="I"
        col=((ni&1)^o) if inn else (1^(no&1)^o)
        if not inn and not col: no+=1; continue
        nx={}
        for v in range(lo+sp if col else lo,W):
            g=([(u,v) for u in range(lo,v-sp+1)] if col else
               [(v,u) for u in range(v+sp,W)])
            if not (bool(col)^inn): g.reverse()
            seen=None
            for e in g:
                p=live.get(e)
                if p is None: continue
                if seen is not None: nx[e]=gate(p,seen,False) if sym else True
                seen=(p if seen is None else gate(p,seen,True)) if sym else True
            if col:
                if seen is None: cost+=1
                elif sym: hh.append(-seen)
        live=nx
        if inn: ni+=1; sp+=1
        else: no+=1; lo+=col
    if not sym: return cost
    assert cost==0
    return total(hh,5)
H=[holes(w,o) for w,o in keys]
masks=[m for m in range(1024) if m.bit_count()<=4]
maskasm={m:[X[e] if m>>k&1 else -X[e] for k,e in enumerate(ends)] for m in masks}
base={m:tuple(holes(w,1-o,m) for w,o in keys) for m in masks}

# Reserve the opposite block's minimum deficit only when using D, not
# Dall: an opposite endpoint might also be one of the represented bin
# vertices. Subtracting its deficit twice would be unsound.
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
        g,i,j=max(((k-d[i]-d[j],i,j) for i,j,k in req),default=(0,0,0))
        if g<=0: return sum(d)
        if sum(d)+g>8: return 9
        best=9
        for a in range(g+1):
            z=list(d); z[i]+=a; z[j]+=g-a
            best=min(best,f(tuple(z)))
            if best==sum(d)+g: break
        return best
    return f((0,)*5)

cache={}
def test(s,m,r):
    b=8-2*s
    caps=tuple(s-k for k in base[r])
    if md(m)+md(r)>b or min(caps)<0: return False
    key=m,b,md(r),caps
    if key not in cache:
        S.conf_budget(600)
        cache[key]=S.solve_limited(assumptions=maskasm[m]+[-D[b-md(r)],-Dall[b]]+
                                    [-u[k] for u,k in zip(H,caps)])
    return cache[key]

print("prefix,anchor,vars,clauses:",W,anchor,top,S.nof_clauses(),flush=True)
start=monotonic()
# Target explicitly surviving branches first, so that new exclusions can
# be distinguished from rediscoveries even if the global budget expires.
for s,l,r in [(0,0,0),(1,0,8),(2,0,9),(3,0,112),(3,0,164),
              (4,0,15),(4,0,389),(4,0,393),(4,0,396),(4,0,480),
              (4,0,523),(4,0,777),(4,16,112),(4,16,224),(4,16,352)]:
    a=test(s,r,l); b=True if a is False else test(s,l,r)
    print("known-open s,L,R two local solver statuses:",s,l,r,a,b,flush=True)
for s,h in [(4,4),(3,3),(2,2),(4,3),(3,2),(4,2),(1,1),(0,0),
            (1,0),(2,1),(2,0),(3,1),(3,0),(4,1),(4,0)]:
    ps=[(l,r) for l in masks for r in masks if l<=r and l.bit_count()+r.bit_count()==h]
    cnt=Counter(); ex=[]
    for l,r in ps:
        if monotonic()-start>242:
            print("PARTIAL",s,h,len(ps),dict(cnt),"examples",ex[:18],flush=True)
            raise SystemExit
        if md(l)+md(r)>8-2*s: cnt["width5-excluded"]+=1; continue
        a=test(s,r,l); b=True if a is False else test(s,l,r)
        if a is False or b is False:
            cnt["rank-bin-excluded-after-width5"]+=1; ex.append((l,r))
        elif a is None or b is None: cnt["budget-unknown"]+=1
        else: cnt["both-local-projections-SAT"]+=1
    print(s,h,len(ps),dict(cnt),"examples",ex[:18],flush=True)
```
