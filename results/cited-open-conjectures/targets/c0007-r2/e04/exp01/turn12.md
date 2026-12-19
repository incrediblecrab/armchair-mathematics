```python
from itertools import combinations as C, permutations
from collections import Counter
from threading import Timer
from time import monotonic
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Reroot the last single-12 template at EVERY regular red edge of X.
# The other two roots are unchanged. Of all templates containing a 12-side,
# only template 1 survived turns 4,10,11. In template 1 the only vertices
# outside X blue to either distinguished root in X are blue to BOTH of the
# unchanged roots. Each regular endpoint has exactly one such blue edge.
V=range(25); X=range(12); Y=range(12,25)
P=list(C(V,2)); EX=list(C(X,2))
eid={z:i+1 for i,z in enumerate(P)}
def e(i,j): return eid[min(i,j),max(i,j)]
h=0x55295ebbc15c780
G=nx.empty_graph(12)
G.add_edges_from(z for i,z in enumerate(EX) if h>>i&1)
aut=list(GraphMatcher(G,G).isomorphisms_iter())
orbits=[{tuple(sorted((p[u],p[v]))) for p in aut} for u,v in [(1,5),(1,9),(8,5)]]
# The two bits of a 12-side may be interchanged: template 1 has one
# triple of each orientation. Hence an excluded oriented orbit excludes
# its reverse too, even if the remaining-case listing included that reverse.
print("unordered root-edge orbit sizes",list(map(len,orbits)),
      "intersections", [len(a&b) for a,b in C(orbits,2)],flush=True)
t=tuple(int(c,16) for c in "111122223344448888cde")
a,b=next((i,j) for i,j in C(range(4),2)
         if sum(m&~((1<<i)|(1<<j))==0 for m in t)==10)
c,d=sorted(set(range(4))-{a,b})
k=(1<<a)|(1<<b)
assert sorted(m for m in t if m&~k and m&k)==sorted([15^(1<<a),15^(1<<b)])
T0=monotonic()

def build(u,v):
    roots={u:a,v:b,12:c,13:d}
    typ={i:((not G.has_edge(i,u))<<a)|((not G.has_edge(i,v))<<b)
         for i in X if i not in (u,v)}
    typ.update(zip(range(14,25),[m for m in t if m&~k]))
    assert sorted(typ.values())==sorted(t)
    Z=[y for y in range(14,25) if typ[y]&(15^k)==15^k]
    assert len(Z)==3
    fixed={}
    for i,j in P:
        if j<12: z=not G.has_edge(i,j)
        elif i in roots and j in roots: z=False
        elif i in roots: z=bool(typ[j]>>roots[i]&1)
        elif j in roots: z=bool(typ[i]>>roots[j]&1)
        elif typ[i]==typ[j] and typ[i].bit_count()==1: z=True
        else: continue
        fixed[e(i,j)]=z
    p=IDPool(start_from=301); F=[]
    def emit(ls):
        out=[]
        for q in ls:
            if type(q) is bool:
                if q: return
            elif abs(q) in fixed:
                if fixed[abs(q)]==(q>0): return
            else: out.append(q)
        F.append(out)
    def neg(q): return not q if type(q) is bool else -q
    def clean(q):
        return fixed[abs(q)]==(q>0) if abs(q) in fixed else q
    def card(ls,ub,guard=()):
        free=[]
        for q in ls:
            if type(q) is not bool: q=clean(q)
            if type(q) is bool: ub-=int(q)
            else: free.append(q)
        if ub<0: emit(guard)
        elif ub<len(free):
            for Q in CardEnc.atmost(free,ub,vpool=p,encoding=EncType.seqcounter).clauses:
                emit(list(guard)+Q)
    def thresholds(ls,lim):
        def join(a,b,orr):
            if type(a) is bool: return (True if orr else b) if a else (b if orr else False)
            if type(b) is bool: return join(b,a,orr)
            z=p.id()
            if orr: F.extend([[z,-a],[z,-b],[-z,a,b]])
            else: F.extend([[-z,a],[-z,b],[z,-a,-b]])
            return z
        s=[True]+[False]*lim
        for z in ls:
            q=clean(z)
            for i in range(lim,0,-1): s[i]=join(s[i],join(s[i-1],q,False),True)
        return s

    delta=[]; units=[]
    for i in V:
        D=thresholds([e(i,j) for j in V if i!=j],13)
        emit([D[7]]); emit([neg(D[13])])
        delta.append(D[8]); units.extend(D[8:13])
    card(units,5)

    # Every regular red edge of X reroots to template 1. Its local
    # orientation cannot be the orbit ruled out in turn 11.
    for i,j in G.edges:
        guard=[delta[i],delta[j]]
        if G.degree(i)!=5 or G.degree(j)!=5 or tuple(sorted((i,j))) in orbits[1]:
            emit(guard)
        else:
            for w in (i,j):
                emit(guard+[e(w,y) for y in Z])
            for y in Z: emit(guard+[-e(i,y),-e(j,y)])
        for y in range(14,25):
            emit([e(w,s) for w in (i,j) for s in range(14,25) if s!=y])

    for m in range(3):
        for A in C(X,m):
            for B in C(Y,5-m):
                emit([e(i,j) for i,j in C(A+B,2)])

    # A red triangle in Y needs its neighbours in X to cover all red
    # edges of X. Encode the five minimal covers directly. A red triangle
    # has at most five common red neighbours in the ENTIRE graph.
    covers=[set(X)-set(S) for S in nx.find_cliques(nx.complement(G))]
    print("root",(u,v),"special columns",Z,"minimal cover sizes",
          sorted(map(len,covers)),flush=True)
    triangles=[]
    for T in C(Y,3):
        te=[e(i,j) for i,j in C(T,2)]
        if any(fixed.get(q,False) for q in te): continue
        red=p.id()
        for q in te: emit([-red,-q])
        emit([red]+te); triangles.append((T,red))
        hits={}
        for w in V:
            if w in T: continue
            ls=[clean(e(w,z)) for z in T]
            if any(z is True for z in ls): hits[w]=True
            else:
                ls=[z for z in ls if z is not False]
                if not ls: hits[w]=False
                elif len(ls)==1: hits[w]=ls[0]
                else:
                    q=p.id()
                    emit([-q]+ls)
                    for z in ls: emit([q,-z])
                    hits[w]=q
        card([neg(q) for q in hits.values()],5,[-red])
        opts=[]
        for A in covers:
            if any(hits[w] is False for w in A): continue
            q=p.id(); opts.append(q)
            for w in A: emit([-q,hits[w]])
        emit([-red]+opts)
    for y in Y: emit([q for T,q in triangles if y not in T])

    # The 10-vertex set P0 (the two fixed blue K5s in Y) has no red
    # triangle. Each regular edge of X forces an orderable 11-side on
    # P0 plus the unused special column. This side has 21..26 red edges.
    for y in Z:
        U=tuple(w for w in Y if w not in Z or w==y)
        assert len(U)==11
        hit=p.id()
        for i,j in G.edges:
            emit([delta[i],delta[j],e(i,y),e(j,y),hit])
        for T,q in triangles:
            if set(T)<=set(U): emit([-hit,-q])
        es=[e(i,j) for i,j in C(U,2)]
        card(es,34,[-hit]); card([-q for q in es],26,[-hit])
        for w in U: card([-e(w,r) for r in U if r!=w],5,[-hit])
    es=[e(i,j) for i,j in C(Y,2)]
    card(es,42)

    # A single common order on Y, with exact nested inward transitions.
    L={e(i,j):p.id() for i,j in C(Y,2)}
    def lt(i,j): return L[e(i,j)] if i<j else -L[e(i,j)]
    for i,j,l in C(Y,3):
        emit([-lt(i,j),-lt(j,l),lt(i,l)]); emit([lt(i,j),lt(j,l),-lt(i,l)])
    R={(s,q):p.id() for q in L if fixed.get(q,True) for s in (1,2,3)}
    for w in Y:
        nb=[y for y in Y if y!=w and fixed.get(e(y,w),True)]
        for i,j in permutations(nb,2):
            q,r=e(i,w),e(j,w)
            for s in (1,2,3,4):
                z=[-lt(i,j),-lt(j,w)] if s%2 else [-lt(w,j),-lt(j,i)]
                emit(z+[-q if s==1 else -R[s-1,q],-r]+([R[s,r]] if s<4 else []))
    # Canonical graph labels only within identical external root types.
    for i in range(14,24):
        j=i+1
        if typ[i]!=typ[j]: continue
        prev=[]
        for w in V:
            if w in (i,j): continue
            x,y=e(i,w),e(j,w)
            if x in fixed and y in fixed and fixed[x]==fixed[y]: continue
            q=p.id()
            for Q in (prev+[-x,y],prev+[x,y,q],prev+[-x,-y,q]): emit(Q)
            prev=[-q]
    return F,fixed

for step,uv in enumerate([(1,5),(8,5)]):
    F,fixed=build(*uv)
    with Solver(name='g4',bootstrap_with=F) as s:
        tm=monotonic()
        timer=Timer(min(180,max(1,(265-(tm-T0))/(2-step))),s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print("template 1 core 2 root",uv,"rerooted Y-order relaxation",ans,
              "conflicts",s.accum_stats()['conflicts'],"sec",round(monotonic()-tm,2),flush=True)
        if ans:
            model=set(s.get_model())
            blue={q for q in range(1,301) if fixed.get(q,q in model)}
            print("unordered sample only, red mask",
                  hex(sum(1<<(q-1) for q in range(1,301) if q not in blue)),flush=True)
```
