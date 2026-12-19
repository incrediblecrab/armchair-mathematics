```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Last branch: a dominating C4 and a private clique of four actual
# winning vacancy positions. Combine the pinned games with one SAT
# instance for existence. In particular every required game reply is
# an existential clause, not merely an edge of the relaxed game board.
start=time.monotonic()
E=list(C(range(4),2))
O=[tuple(j for j in range(4) if j!=d) for d in range(4)]
def graph(n,edges):
    A=[0]*n
    for i,j in edges:A[i]|=1<<j;A[j]|=1<<i
    return tuple(A)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(row):
    return int.from_bytes(np.packbits(row,bitorder='little').tobytes(),'little')
def proj(t,q):
    return sum(((t>>v)&1)<<i for i,v in enumerate(q))
G=graph(8,[(0,1),(1,2),(2,3),(3,0)]+[(i,i+4) for i in range(4)]+list(C(range(4,8),2)))
def extend(a,t):
    b=len(a)
    return tuple(x|(((t>>i)&1)<<b) for i,x in enumerate(a))+(t,)
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
P5={code(graph(5,zip(p,p[1:])),range(5)) for p in permutations(range(5))}
noncycle=set()
for h in range(64):
    a=graph(4,[e for j,e in enumerate(E) if h>>j&1])
    v=1
    for _ in range(3):
        for i in tuple(bits(v)):v|=a[i]
    if v==15 and not all(x.bit_count()==2 for x in a):noncycle.add(h)
@lru_cache(None)
def variables(b):
    c=list(CR(range(b),3))
    return c,{x:i for i,x in enumerate(c)}
@lru_cache(None)
def pr(b,q):
    return proj(np.arange(1<<b),q)
def build(a):
    b=len(a);T=np.arange(1<<b);ok=T&15!=0
    for q in C(range(b),5):
        h=code(a,q)
        if F[h].any():ok &= ~F[h,pr(b,q)]
    z=T[ok]
    pair=np.ones((2,len(z),len(z)),bool)
    for q in C(range(b),4):
        h=code(a,q);v=pr(b,q)[z]
        pair &= ~F2[:,h,v[:,None],v[None,:]]
    valid=pack(ok);full=(1<<b)-1|(valid<<b)
    B=[m|1<<i|(pack(ok&((T>>i)&1!=0))<<b) for i,m in enumerate(a)]
    rows=[]
    for j,t in enumerate(z):
        t=int(t);pp=[]
        for e in range(2):
            v=np.zeros(len(T),bool);v[z]=pair[e,j];pp.append(pack(v))
        rows.append((t,pp[0],pp[1]))
    B += [0]*len(T)
    for t,p0,p1 in rows:B[b+t]=t|1<<(b+t)|p1<<b
    cs,ix=variables(b);steps=[tuple(bits(m|1<<i)) for i,m in enumerate(a)]
    M=[tuple(sorted({ix[tuple(sorted(s))] for s in product(*(steps[i] for i in c))}))
       for c in cs]
    return a,valid,full,B,rows,M
base=build(G)
types=list(bits(base[1]))
children={t:build(extend(G,t)) for t in types}
print("root types / child types range / initialization seconds",len(types),
      (min(z[1].bit_count() for z in children.values()),
       max(z[1].bit_count() for z in children.values())),round(time.monotonic()-start,1),flush=True)

forced={int(s,16) for s in
        "0f 14 1a 1f 25 28 2f 35 3a 41 4a 4f 65 6a 73 76 82 85 8f 95 9a b3 b9 c5 ca d9 dc e6 ec".split()}
assert forced<=set(types)
# X_t: some unpinned vertex of trace t exists.
# Y_t: some such vertex wins at its private vacancy.
# An X representative need not be the Y representative.
X=lambda t:1+t
Y=lambda t:257+t
def color(t):
    m=t&15
    return m.bit_length()-1 if m.bit_count()==1 else -1
def canmark(t):
    d=color(t)
    return d>=0 and (t>>4)|(1<<d)==15
def swaptype(t,c,e):
    return (t&~(1<<(4+c)))|(e<<(4+c))
sv=Solver(name="g4");seen=set();count=Counter()
def clause(ls,tag):
    k=tuple(sorted(set(ls)))
    if k in seen or any(-i in k for i in k):return
    seen.add(k);count[tag]+=1;sv.add_clause(k)
for t in range(256):
    if t not in types:clause([-X(t)],'invalid')
    if not canmark(t) or t not in types:clause([-Y(t)],'unmarked')
    else:clause([-Y(t),X(t)],'mark implies presence')
for t in forced:clause([X(t)],'previously forced')
for t,p0,p1 in base[4]:
    for s in types:
        if s>t and not ((p0|p1)>>s&1):
            clause([-X(t),-X(s)],'incompatible')

f256=(1<<256)-1
def unlift(m):return (m|(m>>256))&f256
def lift(m):return m|(m<<256)
def trans_mask(cm,c,j):
    ans=0
    for t in bits(cm):
        for e in (0,1):
            if swaptype(t,c,e)==j:ans|=1<<(t+256*e)
    return ans
@lru_cache(None)
def repl(c,j):
    return trans_mask(f256,c,j)
c0,ix0=variables(8)
# An additional required marked pin implies, in the coordinates of the
# swapped transversal, every forced trace occurs. A former pin may be
# the required extra, but the new pin itself cannot count as an extra.
def conditions(a,valid,g,guard,pm,mm):
    b=len(a);off=(1<<b)-1
    closed=[u|1<<i for i,u in enumerate(a)]
    V=np.array(list(bits(valid)),int)
    def domain(on,no):
        return unlift(sum(1<<int(t) for t in V[((V&on)==on)&((V&no)==0)]))
    def addm(m,tag):
        clause(guard+[X(t) for t in bits(m)],tag)
    for q in C(range(b),4):
        if code(a,q) not in noncycle:continue
        anti=off
        for i in q:anti&=~closed[i]
        if not anti:addm(domain(0,sum(1<<i for i in q)),'noncycle four-set')
    for i,j in permutations(range(b),2):
        if not a[i]&~closed[j]:addm(domain(1<<i,1<<j),'no fold')
    for q in C(range(b),5):
        if code(a,q) not in P5:continue
        anti=off
        for i in q:anti&=~closed[i]
        if any(anti&~closed[i] for i in bits(anti)):continue
        qq=sum(1<<i for i in q)
        cand=0
        z=valid
        for i in q:z&=~(g[3][i]>>b)
        for t,p0,p1 in g[4]:
            if z>>t&1 and ((anti&~t) or (p0&z)):cand|=1<<(t&255)
        addm(cand,'P5 nonadjacent antineighbors')
    if pm is not None:
        c=color(pm)
        back=G[4+c]|(pm&(1<<(4+c)))
        for j in forced:
            if j!=back:addm(unlift(valid&repl(c,j)),'swapped forced presence')
        # Conversely the old pin is an extra marked vertex in the
        # swapped frame. Do not equate the two frames' presence variables.

def game(g,allow,mar,pm,old,prior):
    a,v0,_,B,rows,M=g;b=len(a);fp=(1<<b)-1
    valid=v0&(allow if b==8 else lift(allow))
    z=valid
    if pm is not None:
        d=color(pm)
        # When using the swapped frame its allowable winning extras
        # have exactly the same universal cross-class adjacency rule.
        for t in bits(valid):
            j=swaptype(t&255,d,t>>8)
            # Do NOT apply a model-specific absence in one frame to
            # another frame. 'allow' contains only literally impossible
            # types (SAT negative failed literals) for the labeled root.
            if not (allow>>j&1):z&=~(1<<t)
        valid=z
    full=fp|(valid<<b)
    cs,ix=variables(b)
    L=[full&~(B[i]|B[j]|B[k]) for i,j,k in cs]
    if b==9:
        t=a[8]&255
        for c,om in zip(c0,old):
            L[ix[c]] &= om&255 | ((om>>(8+t)&1)<<8) | (lift(om>>8)<<9)
    for i in range(len(cs)):
        if prior is not None:L[i]&=prior[i]
    for d,o in enumerate(O):
        m=mar if b==8 else lift(mar)
        if pm is not None:
            c=color(pm)
            for t in bits(valid&m):
                j=swaptype(t&255,c,t>>8)
                if not(mar>>j&1) or (color(t)!=c and not(t&256)):m&=~(1<<t)
        mask=1<<(4+d)
        if b==9 and color(a[8])==d and mar>>(a[8]&255)&1:mask|=256
        L[ix[o]] &= mask|(m<<b)
    req=[(ix[o],4+d) for d,o in enumerate(O)]
    if pm is not None:req.append((ix[O[color(pm)]],8))
    while all(L[c]>>v&1 for c,v in req):
        pre={}
        for m in set(L):
            p=0
            for v in bits(m):p|=B[v]
            pre[m]=p
        R=[pre[m] for m in L];N=L.copy()
        for i,ds in enumerate(M):
            w=L[i]
            if w:
                for j in ds:
                    w&=R[j]
                    if not w:break
            N[i]=w
        if N==L:return L,valid,req
        L=N
    return None,valid,req

def obligations(g,L,req,guard):
    a=g[0];b=len(a);B=g[3];M=g[5];cs,ix=variables(b);fp=(1<<b)-1
    def need(c,m):
        if m&fp:return
        cand=unlift(m>>b);fn=Y if cs[c] in O else X
        clause(guard+[fn(t) for t in bits(cand)],'game witness')
    for c,m in enumerate(L):need(c,m)
    for c,r in req:
        for j in M[c]:need(j,L[j]&B[r])

allow=base[1];mar=sum(1<<t for t in types if canmark(t))
cache={};oldroot=None
def solve_branch(g,pm,old,guard):
    key=(g[0],pm)
    L,valid,req=game(g,allow,mar,pm,old,cache.get(key))
    if L is None:clause(guard,'pinned game contradiction');return None
    cache[key]=L
    obligations(g,L,req,guard)
    conditions(g[0],valid,g,guard,pm,mar)
    return L

for roundno in range(1,12):
    if time.monotonic()-start>260:break
    oldallow=allow;oldmar=mar
    L=solve_branch(base,None,None,[])
    if L is not None:
        for t in bits(allow):
            g=children[t]
            K=solve_branch(g,None,L,[-X(t)])
            if K is not None:
                # A child fixed point bounds every actual vertex of
                # this type whenever the robber is at that vertex.
                for c in c0:
                    i=ix0[c];j=variables(9)[1][c]
                    if not K[j]&256:L[i]&=~(1<<(8+t))
                if mar>>t&1:
                    if not K[variables(9)[1][O[color(t)]]]&256:
                        clause([-Y(t)],'pin not winning')
                    else:solve_branch(g,t,L,[-Y(t)])
            if not sv.solve():break
    if not sv.solve():
        print('UNSAT at round',roundno,'clauses',dict(count),flush=True);break
    allow=sum(1<<t for t in bits(allow) if sv.solve(assumptions=[X(t)]))
    mar=sum(1<<t for t in bits(mar) if sv.solve(assumptions=[Y(t)]))
    nf={t for t in bits(allow) if not sv.solve(assumptions=[-X(t)])}
    print('round',roundno,'possible',allow.bit_count(),'mandatory',len(nf),
          'possible additional winning traces',[hex(t) for t in bits(mar)],
          'root states',sum(m.bit_count() for m in L) if L else 0,
          'clauses',len(seen),'seconds',round(time.monotonic()-start,1),flush=True)
    if oldallow==allow and oldmar==mar and nf==forced and L==oldroot:break
    forced=nf;oldroot=L.copy()
else:print('round cap')
if sv.solve():
    print('remaining mandatory traces',','.join(f'{t:02x}' for t in sorted(forced)),
          'clause sources',dict(count),flush=True)
sv.delete()
```
