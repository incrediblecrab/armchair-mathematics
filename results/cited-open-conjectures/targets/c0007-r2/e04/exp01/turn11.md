```python
from itertools import combinations as C, permutations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Only these nine rooted 12-core cases remained open in turn 10.
# Use the exact red degrees inside the 13-vertex complement Y, and give
# Y one shared total order. Also enforce, for each external pair p,q:
# if Y-{p,q} is triangle-free, it is an 11-vertex catalogue member with
# 21..26 red edges and maximum red degree 5. A red edge of X with just
# p,q as external blue neighbours forces exactly this condition.
tasks = {
    1: ("111122223344448888cde", [(1,5),(1,9),(8,5)]),
    5: ("111122223344448889cce", [(1,5),(8,5)]),
    10: ("11112222334444889accc", [(1,5),(1,9),(8,5)]),
    13: ("11112222334445888accc", [(1,5)]),
}
X=range(12); Y=range(12,25); Z=range(14,25); V=range(25)
P=list(C(V,2)); EX=list(C(X,2))
eid={p:k+1 for k,p in enumerate(P)}
def e(a,b): return eid[min(a,b),max(a,b)]
h=0x55295ebbc15c780
redX={p for k,p in enumerate(EX) if h>>k&1}
degX=[sum(v in p for p in redX) for v in X]
print("core red edges",len(redX),"red degrees",degX,flush=True)

# Generate orderable one-column attachments for this core directly by
# enumerating orders modulo automorphisms, with no restriction on the gap.
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
g=nx.empty_graph(12); g.add_edges_from(redX)
aut=list(GraphMatcher(g,g).isomorphisms_iter())
def trans(m,p): return sum(1<<p[v] for v in X if m>>v&1)
local={p:k+1 for k,p in enumerate(EX)}
f=[[-local[a,b],-local[a,c],-local[b,c]] for a,b,c in C(X,3)]
f += [[local[a,f],local[b,f],local[b,j],local[c,j],local[c,d]] for a,b,c,d,j,f in C(X,6)]
contains=[sum(1<<m for m in range(4096) if m>>v&1) for v in X]
pat=[]
for T in C(X,5):
    for j in range(6):
        w=T[:j]+(-1,)+T[j:]
        path=[w[i] for i in (0,5,1,4,2,3)]
        core,bad=0,(1<<4096)-1
        for a,b in zip(path,path[1:]):
            if min(a,b)<0: bad &= contains[max(a,b)]
            else: core |= 1<<(local[min(a,b),max(a,b)]-1)
        pat.append((core,bad,0 if j==0 else T[j-1]+1,13 if j==5 else T[j]+1))
allowed=set()
with Solver(name='g4',bootstrap_with=f) as s:
    while s.solve():
        m=sum(1<<k for k,z in enumerate(s.get_model()[:66]) if z>0)
        s.add_clause([-(k+1) if m>>k&1 else k+1 for k in range(66)])
        if m.bit_count()!=len(redX): continue
        gg=nx.empty_graph(12); gg.add_edges_from(p for k,p in enumerate(EX) if m>>k&1)
        mp=next(GraphMatcher(gg,g).isomorphisms_iter(),None)
        if mp is None: continue
        bs=[0]*13
        for core,bad,lo,hi in pat:
            if core&m==0:
                for j in range(lo,hi): bs[j]|=bad
        bad=(1<<4096)-1
        for v in bs: bad &= v
        ok=((1<<4096)-1)^bad
        while ok:
            b=ok&-ok; allowed.add(trans(b.bit_length()-1,mp)); ok-=b
A=set()
for m in sorted(allowed):
    if m not in A: A.update(trans(m,p) for p in aut)
assert len(A)==1398
bans=[tuple(v for v in X if m>>v&1) for m in range(1,4096)
      if m not in A and all(m^(1<<v) in A for v in X if m>>v&1)]
assert len(bans)==548

def build(t,uv):
    t=tuple(int(c,16) for c in t)
    a,b=next((a,b) for a,b in C(range(4),2)
             if sum(not (m&~((1<<a)|(1<<b))) for m in t)==10)
    k=(1<<a)|(1<<b); c,d=sorted(set(range(4))-{a,b})
    u,v=uv
    roots={u:a,v:b,12:c,13:d}
    def xr(x,y): return (min(x,y),max(x,y)) in redX
    typ={w:(int(not xr(w,u))<<a)|(int(not xr(w,v))<<b)
         for w in X if w not in roots}
    typ.update(zip(Z,[m for m in t if m&~k]))
    assert sorted(typ.values())==sorted(t)
    fixed={}
    for i,j in P:
        if j<12: z=not xr(i,j)
        elif i in roots and j in roots: z=False
        elif i in roots: z=bool(typ[j]>>roots[i]&1)
        elif j in roots: z=bool(typ[i]>>roots[j]&1)
        elif typ[i]==typ[j] and typ[i].bit_count()==1: z=True
        else: continue
        fixed[e(i,j)]=z
    p=IDPool(start_from=301); F=[]
    def cl(ls):
        a=[]
        for q in ls:
            if abs(q) not in fixed: a.append(q)
            elif fixed[abs(q)]==(q>0): return
        F.append(a)
    def card(ls,k,cond=()):
        free=[]; z=0
        for q in ls:
            if abs(q) not in fixed: free.append(q)
            else: z+=fixed[abs(q)]==(q>0)
        k-=z
        if k<0: cl(cond)
        elif k<len(free):
            for Q in CardEnc.atmost(free,k,vpool=p,encoding=EncType.seqcounter).clauses:
                cl(list(cond)+Q)
    def thresh(ls,lim):
        # Bidirectional comparator network; handles constants by folding.
        def op(a,b,disj):
            if type(a)==bool: return (True if disj else b) if a else (b if disj else False)
            if type(b)==bool: return op(b,a,disj)
            w=p.id()
            for Q in ([[w,-a],[w,-b],[-w,a,b]] if disj else
                      [[-w,a],[-w,b],[-a,-b,w]]): cl(Q)
            return w
        T=[True]+[False]*lim
        for q in ls:
            x=(fixed[abs(q)]==(q>0)) if abs(q) in fixed else q
            for j in range(lim,0,-1): T[j]=op(T[j],op(x,T[j-1],False),True)
        return T
    def emit(ls):
        if any(z is True for z in ls): return
        cl([z for z in ls if z is not False])
    def neg(q): return not q if type(q)==bool else -q
    delta={}; extra=[]
    for i in V:
        D=thresh([e(i,j) for j in V if j!=i],13)
        emit([D[7]]); emit([neg(D[13])])
        delta[i]=D[8]
        extra.extend(D[8:13])
    card([q for q in extra if type(q)!=bool],5-sum(q is True for q in extra))
    for y in Y:
        for B in bans: cl([-e(x,y) for x in B])
    for n in range(3):
        for U in C(X,n):
            for T in C(Y,5-n):
                cl([e(i,j) for i,j in C(U+T,2)])

    # A red edge in X with two degree-17 endpoints completes a full-degree
    # rooted K4 with 12,13. In every surviving single-12 template the two
    # local red degrees are 5,5. This also follows here from external blue
    # degrees d_X-4 and the exclusion of two disjoint 12-sides.
    for i,j in redX:
        if min(degX[i],degX[j])<5: emit([delta[i],delta[j]])
        for z in Z:
            cl([e(w,y) for w in (i,j) for y in Z if y!=z])

    triangles=[]
    for T in C(Y,3):
        edges=[e(i,j) for i,j in C(T,2)]
        if any(fixed.get(q,False) for q in edges): continue
        q=p.id()
        for z in edges: cl([-q,-z])
        cl([q]+edges)
        triangles.append((set(T),q))
    for y in Y: cl([q for T,q in triangles if y not in T])

    # The only two external neighbours of a regular red edge in X must
    # lie in Z, one from each endpoint. Set an indicator for the resulting
    # triangle-free deletion. Its 11 vertices obey the catalogue bounds.
    for y,z in C(Z,2):
        hit=p.id()
        for i,j in redX:
            if min(degX[i],degX[j])!=5: continue
            for a,b in ((y,z),(z,y)):
                emit([delta[i],delta[j],-e(i,a),-e(j,b),hit])
        U=tuple(w for w in Y if w not in (y,z))
        for T,q in triangles:
            if y not in T and z not in T: cl([-hit,-q])
        for w in U:
            card([-e(w,r) for r in U if r!=w],5,[-hit])
        es=[e(i,j) for i,j in C(U,2)]
        # e_R(U)=e_R(Y)-d_R(y)-d_R(z)+red(yz). The direct
        # cardinalities are redundant but independent of any order.
        # Apply their cheaper lower-blue-degree version above; encode
        # the two global thresholds once for Y via exact degree identity below.
    Yred=thresh([-e(i,j) for i,j in C(Y,2)],46)
    emit([Yred[36]])  # C(13-4,2)
    for T,q in triangles:
        # A red triangle has at most five common red neighbours globally.
        ns=[]
        for w in V:
            if w in T: continue
            es=[e(w,r) for r in T]
            if any(fixed.get(z,False) for z in es): continue
            t0=p.id(); cl([t0]+es); ns.append(t0)
        card(ns,5,[-q])

    # Give all of Y one actual order. Shared-endpoint inward steps track
    # exactly the five blue edges, without assuming any consecutive class.
    L={e(i,j):p.id() for i,j in C(Y,2)}
    def lt(i,j): return L[e(i,j)] if i<j else -L[e(i,j)]
    for i,j,k0 in C(Y,3):
        cl([-lt(i,j),-lt(j,k0),lt(i,k0)]); cl([lt(i,j),lt(j,k0),-lt(i,k0)])
    R={(t,e(i,j)):p.id() for t in (1,2,3) for i,j in C(Y,2)
       if fixed.get(e(i,j),True)}
    for w in Y:
        nb=[y for y in Y if y!=w and fixed.get(e(y,w),True)]
        for i,j in permutations(nb,2):
            A0,B0=e(i,w),e(j,w)
            for t0 in (1,2,3,4):
                Q=[-lt(i,j),-lt(j,w)] if t0%2 else [-lt(w,j),-lt(j,i)]
                Q += [-A0 if t0==1 else -R[t0-1,A0],-B0]
                if t0<4: Q.append(R[t0,B0])
                cl(Q)
    for i in range(14,24):
        j=i+1
        if typ[i]!=typ[j]: continue
        prev=[]
        for w in V:
            if w in (i,j): continue
            a0,b0=e(i,w),e(j,w)
            if a0 in fixed and b0 in fixed and fixed[a0]==fixed[b0]: continue
            q=p.id()
            for Q in (prev+[-a0,b0],prev+[a0,b0,q],prev+[-a0,-b0,q]): cl(Q)
            prev=[-q]
    return F,fixed

def timed(s,secs):
    clock=Timer(secs,s.interrupt); clock.start()
    try: return s.solve_limited(expect_interrupt=True)
    finally: clock.cancel(); clock.join(); s.clear_interrupt()

todo=[(i,t,uv) for i,(t,ls) in tasks.items() for uv in ls]
start=monotonic(); res=Counter()
for j,(i,t,uv) in enumerate(todo):
    F,fixed=build(t,uv)
    with Solver(name='g4',bootstrap_with=F) as s:
        tm=monotonic()
        ans=timed(s,max(.2,min(65,(262-(tm-start))/(len(todo)-j))))
        res[i,str(ans)]+=1
        print("template",i,"root",uv,"Y-order relaxation",ans,
              "conflicts",s.accum_stats()['conflicts'],"sec",round(monotonic()-tm,2),flush=True)
        if ans:
            model=set(s.get_model())
            blue={z for z in range(1,301) if fixed.get(z,z in model)}
            print("unordered sample, 1=red",hex(sum(1<<(z-1) for z in range(1,301) if z not in blue)),
                  "blue count",len(blue),flush=True)
print("remaining-case outcomes:",dict(sorted(res.items())))
```
