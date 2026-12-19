```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# In a minimum counterexample to the four-set hypothesis, even a CORE
# vertex v cannot satisfy N(v) <= N[w], w != v. In G-v replace v by w
# in the connected dominating set: every former core neighbor of v is
# w or adjacent to w. The new set has at most four vertices. Shadow v
# by w; after a shadow capture on w, one cop holds w while a helper
# reaches v. This works also for v,w nonadjacent.
#
# Test conditional witness existence by SAT. X_t denotes presence of
# at least one off-template vertex of trace t. No upper multiplicities.
# Pin one actual vertex of each hypothesized present type in turn.
# Every resulting local obligation is imposed conditionally on X_t.
# More than one X may be true; opposite adjacencies to the same type
# are deliberately allowed. UNSAT is the useful direction.

E=list(C(range(4),2))
O=[tuple(j for j in range(4) if j!=d) for d in range(4)]
cores={'claw':[(0,1),(0,2),(0,3)],'C4':[(0,1),(1,2),(2,3),(3,0)]}
def graph(n,es):
    a=[0]*n
    for i,j in es:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def enc(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def orbit(g):
    return {enc(g,p) for p in permutations(range(len(g)))}
claw=orbit(graph(4,cores['claw']))
cyc=orbit(graph(4,cores['C4']))
bad4=set().union(*(orbit(graph(4,es)) for es in
                   [[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,0),(0,3)],E[:-1],E]))
p5=orbit(graph(5,[(0,1),(1,2),(2,3),(3,4)]))
F1=np.zeros((1024,32),bool)
F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F1[enc(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,enc(a,range(4)),a[4]&15,a[5]&15]=1
anyF=F1.any(axis=1)
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
def pack(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def proj(T,q):
    return sum(((T>>i)&1)<<j for j,i in enumerate(q))
def board(name,h):
    if name=='claw':
        lab=[(0,0)]+[(i,x) for i in (1,2,3) for x in (0,1)]
        a=graph(11,cores[name]+[(d,4+j) for j,(d,x) in enumerate(lab)]+
                [(4+i,4+j) for (i,(d,x)),(j,(e,y)) in C(enumerate(lab),2)
                 if d!=e and (d==0 or x!=y)])
        return a,[(O[d],4+j) for j,(d,x) in enumerate(lab)]
    a=graph(8,cores[name]+[(i,i+4) for i in range(4)]
            +[(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
    return a,list(zip(O,range(4,8)))
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>j)&1)<<b) for j,m in enumerate(a))+(t,)
def run(name,h,end):
    a,req=board(name,h);b=len(a)
    T=np.arange(1<<b,dtype=np.int32);ok=T&15!=0
    for q in C(range(b),5):
        hq=enc(a,q)
        if anyF[hq]:ok &= ~F1[hq,proj(T,q)]
    T=T[ok];n=len(T);allx=(1<<n)-1
    P=np.ones((2,n,n),bool)
    for q in C(range(b),4):
        v=proj(T,q)
        P &= ~F2[:,enc(a,q),v[:,None],v[None,:]]
    PM=[[pack(row) for row in P[e]] for e in range(2)]
    tx=[pack((T>>i)&1) for i in range(b)]
    # For child t, each unpinned candidate is represented by its
    # parent type s. Restriction to its desired adjacency to t is
    # applied BEFORE projection back to s, never after an intersection.
    stats=Counter();solver=Solver(name='g4');seen=set();aux=n
    @lru_cache(maxsize=60000)
    def mask0(on,off):
        m=allx
        for i in bits(on):m&=tx[i]
        for i in bits(off):m&=~tx[i]
        return m
    def add(guard,S,tag):
        if guard>=0 and S>>guard&1:return
        if S.bit_count()>70:return  # omit broad clauses, never strengthen
        key=(guard,S)
        if key in seen:return
        seen.add(key);stats[tag]+=1
        solver.add_clause(([-guard-1] if guard>=0 else [])+[i+1 for i in bits(S)])
    conjunctions={}
    def pairneed(guard,alt,U,W,e,tag):
        nonlocal aux
        # Satisfaction by two unpinned vertices. Same type is permitted,
        # including a nonedge between two distinct copies.
        if (U.bit_count()*W.bit_count()>900 or alt.bit_count()>45):return
        left=0;right=0;terms=set()
        for i in bits(U):
            partners=W&PM[e][i]
            if partners:left|=1<<i;right|=partners
            for j in bits(partners):
                if i==j:alt|=1<<i
                else:terms.add(tuple(sorted((i,j))))
        add(guard,alt|left,tag);add(guard,alt|right,tag)
        if len(terms)>75 or (guard>=0 and alt>>guard&1):return
        ds=[]
        for i,j in terms:
            if alt>>i&1 or alt>>j&1:continue
            if (i,j) not in conjunctions:
                aux+=1;conjunctions[i,j]=aux
                solver.add_clause([-aux,i+1]);solver.add_clause([-aux,j+1])
            ds.append(conjunctions[i,j])
        solver.add_clause(([-guard-1] if guard>=0 else [])+
                          [i+1 for i in bits(alt)]+ds)
        stats[tag+'-joint']+=1
    for j in range(n):
        for k in bits(((allx^(PM[0][j]|PM[1][j]))>> (j+1))<<(j+1)):
            solver.add_clause([-j-1,-k-1]);stats['incompatible']+=1
    def generate(j):
        A=a if j<0 else extend(a,int(T[j]))
        m=len(A);fp=(1<<m)-1;base=(1<<b)-1;last=1<<b
        B=[x|1<<i for i,x in enumerate(A)]
        p0=allx if j<0 else PM[0][j]
        p1=allx if j<0 else PM[1][j]
        def domain(on,off):
            assert not on&off
            return mask0(on&base,off&base)&(p1 if on&last else p0 if off&last else p0|p1)
        def pin(on,off):
            y=fp
            for i in bits(on):y&=A[i]
            for i in bits(off):y&=~B[i]
            return y
        def singleton(on,off,tag):
            if not pin(on,off):add(j,domain(on,off),tag)
        for i in range(m):
            for k in range(m):
                if i!=k and not(A[i]&~B[k]):
                    # A pin equal to k is NOT a witness even if i~k.
                    add(j,domain(1<<i,1<<k),'fold')
        for q in C(range(m),3):
            off=sum(1<<v for v in q)
            singleton(0,off,'opening')
            # If a cop can already capture the robber on a move to q
            # this required state would not have been safe initially.
            for c,r in req:
                if r in q:continue
                if any(all(B[u]>>v&1 for u,v in zip(c,s)) for s in permutations(q)):
                    if not pin(1<<r,off):
                        # A pass at the old pinned robber location is legal.
                        if not ((1<<r)&pin(0,off)):
                            add(j,domain(1<<r,off),'reply')
        # For an allowed alternate four-core either somebody misses it,
        # or every pair of private classes has an edge. In a claw each
        # leaf additionally has a nonadjacent same-class pair (turn 7).
        def twowitness(on0,off0,on1,off1,e,alternative,qp,tag):
            p=pin(on0,off0)&~qp;s=pin(on1,off1)&~qp
            left=domain(on0,off0);right=domain(on1,off1)
            alt=alternative
            for v in bits(p):
                if s&(A[v] if e else fp^B[v]):return
                if e and off1>>v&1:continue
                if not e and on1>>v&1:continue
                alt|=domain(on1|((1<<v) if e else 0),off1|(0 if e else 1<<v))
            for v in bits(s):
                if e and off0>>v&1:continue
                if not e and on0>>v&1:continue
                alt|=domain(on0|((1<<v) if e else 0),off0|(0 if e else 1<<v))
            pairneed(j,alt,left,right,e,tag)
        for q in C(range(m),4):
            k=enc(A,q)
            if k not in bad4|claw|cyc:continue
            off=sum(1<<v for v in q)
            if pin(0,off):continue
            alt=domain(0,off)
            if k in bad4:add(j,alt,'anti4');continue
            for u,v in C(q,2):
                twowitness(1<<u,off^(1<<u),1<<v,off^(1<<v),1,alt,off,'core-edge')
            if k in claw:
                for u in q:
                    if (A[u]&off).bit_count()==1:
                        twowitness(1<<u,off^(1<<u),1<<u,off^(1<<u),0,alt,off,'leaf-pair')
        for q in C(range(m),5):
            if enc(A,q) not in p5:continue
            off=sum(1<<v for v in q)
            twowitness(0,off,0,off,0,0,off,'anti5')
    generate(-1)
    init=solver.solve()
    print(name,h,'types',n,'base obligations SAT',init,flush=True)
    order=sorted(range(n),key=lambda j:(int(T[j]&15).bit_count(),int(T[j])))
    done=0
    for j in order:
        if time.monotonic()>end:break
        if not solver.solve(assumptions=[j+1]):
            solver.add_clause([-j-1]);continue
        generate(j);done+=1
        if not solver.solve():break
    sat=solver.solve()
    if sat:
        poss=[j for j in range(n) if solver.solve(assumptions=[j+1])]
        forced=[j for j in poss if not solver.solve(assumptions=[-j-1])]
        print('  conditional branches generated',done,'SAT; possible',len(poss),
              'mandatory',len(forced),[hex(int(T[j])) for j in forced[:30]],
              'min observed model size (not optimized)',
              sum(0<x<=n for x in (solver.get_model() or [])),flush=True)
    else:
        print('  UNSAT after',done,'generated branches',flush=True)
    print('  clauses by source',dict(stats),flush=True)
    solver.delete()
t0=time.monotonic()
jobs=[('claw',0),('C4',19),('C4',31),('C4',63)]
for z,(name,h) in enumerate(jobs):
    now=time.monotonic()
    run(name,h,now+max(0,(t0+275-now)/(len(jobs)-z)))
```
