```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Try to remove the entire P5-antineighborhood premise from the proof.
# Turn 4 is used only for the allowable transversal masks. In the
# diamond branch, a star centered at core color 2 is mandatory; of its
# surviving orbits only 43 and 63 contain such a star, and turn 15
# excluded 43. For K4 only masks containing a perfect matching matter.
E=list(C(range(4),2)); O=[tuple(i for i in range(4) if i!=d) for d in range(4)]
def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def hg(h):
    return graph(4,[e for j,e in enumerate(E) if h>>j&1])
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def ext(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
bad4={code(graph(4,ee),p) for ee in
      [[(0,1),(1,2),(2,3)],[(0,1),(1,2),(2,0),(0,3)]] for p in permutations(range(4))}
conn=set()
for h in range(64):
    m=1;a=hg(h)
    for _ in range(3):
        for v in tuple(bits(m)):m|=a[v]
    if m==15:conn.add(h)
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool)
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
@lru_cache(None)
def cops(b):
    cs=list(CR(range(b),3));return cs,{c:i for i,c in enumerate(cs)}
def proj(t,q):
    return sum(((t>>v)&1)<<j for j,v in enumerate(q))
def board(a,parent):
    b=len(a)
    if parent is None:
        T=np.arange(1<<b,dtype=np.int32);T=T[T&15!=0]
        qs=C(range(b),5)
    else:
        ot=parent[0];T=np.r_[ot,ot|(1<<(b-1))]
        qs=(q+(b-1,) for q in C(range(b-1),4))
    ok=np.ones(len(T),bool)
    for q in qs:
        ff=F[code(a,q)]
        if ff.any():ok&=~ff[proj(T,q)]
    T=T[ok];n=len(T);f=(1<<n)-1
    P=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=proj(T,q);P&=~np.packbits(ff[:,:,u],axis=2,bitorder='little')[:,u,:]
    rows=[[int.from_bytes(x.tobytes(),'little')&f for x in rr] for rr in P]
    op=[v|pack((T>>i)&1)<<b for i,v in enumerate(a)]
    op += [int(t)|v<<b for t,v in zip(T,rows[1])]
    cl=[v|1<<i for i,v in enumerate(op)]
    co=[((1<<(b+n))-1)^v for v in cl[:b]]
    co += [(((1<<b)-1)^int(t))|v<<b for t,v in zip(T,rows[0])]
    return T,op,cl,co,rows
def run(name,h,end):
    ce=E if name=='K4' else E[:-1];core=graph(4,ce)
    reps=[0,7,30,31,63] if name=='K4' else [1,7,31,43,45,63]
    aut=[p for p in permutations(range(4)) if code(core,p)==code(core,range(4))]
    H={code(hg(g),p) for g in reps for p in aut}
    a=graph(8,ce+[(i,i+4) for i in range(4)]+
            [(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
    counts=Counter();cuts=Counter();decisions=Counter();front=[];first=[]
    def visit(a,req,parent,dep,path):
        if time.monotonic()>end:return -1
        counts[dep]+=1;b=len(a);fp=(1<<b)-1
        T,op,cl,co,rows=board(a,parent);n=len(T);full=(1<<(b+n))-1
        cs,ix=cops(b);L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
        if parent is not None:
            ot,ol=parent;m=b-1;low=(1<<m)-1
            id0={int(t):j for j,t in enumerate(ot)}
            im=np.array(list(range(m))+[m+id0[a[-1]]]+[m+id0[int(t)&low] for t in T])
            for c,w in zip(cops(m)[0],ol):
                ar=np.unpackbits(np.frombuffer(w.to_bytes((m+len(ot)+7)//8,"little"),np.uint8),
                                 bitorder="little")
                L[ix[c]] &= pack(ar[im])
        marks=[[v for c,v in req if c==o] for o in O]
        for q in product(*marks):
            g=code(a,q)
            if g not in H:cuts['transversal']+=1;return 0
            for d,o in enumerate(O):
                mask=sum(1<<j for j,e in enumerate(E) if d in e)
                z=np.full(n,g&~mask,int);zp=np.full(b,g&~mask,int)
                for j,e in enumerate(E):
                    if d in e:
                        v=q[sum(e)-d]
                        z|=((T>>v)&1)<<j
                        zp|=np.array([((m>>v)&1)<<j for m in a])
                L[ix[o]] &= pack(np.isin(zp,list(H)))|pack(np.isin(z,list(H)))<<b
        steps=[list(bits(m|1<<v)) for v,m in enumerate(a)]
        M=[tuple({ix[tuple(sorted(t))] for t in product(*(steps[i] for i in c))}) for c in cs]
        while True:
            if not all(L) or any(not L[ix[c]]>>r&1 for c,r in req):
                cuts['game']+=1;return 0
            W={}
            for m in set(L):
                v=0
                for i in bits(m):v|=cl[i]
                W[m]=v
            R=[W[m] for m in L];N=L.copy()
            for i,ds in enumerate(M):
                v=L[i]
                for j in ds:
                    v&=R[j]
                    if not v:break
                N[i]=v
            if N==L:break
            L=N
        needs={}
        def need(c,m,tag):
            if m&fp:return
            s=m>>b
            if s not in needs or (c is not None and needs[s][0] is None):needs[s]=(c,tag)
        for c,w in zip(cs,L):need(c,w,'opening')
        for c,r in req:
            for j in M[ix[c]]:need(cs[j],cl[r]&L[j],'reply')
        for i,j in permutations(range(b),2):need(None,op[i]&co[j],'fold')
        for q in C(range(b),4):
            k=code(a,q)
            if k not in conn:continue
            anti=full
            for i in q:anti&=co[i]
            if anti&fp:continue
            if k in bad4:need(None,anti,'not P4/paw');continue
            priv=[]
            for i in q:
                s=op[i]&~sum(1<<v for v in q)
                for j in q:
                    if i!=j:s&=co[j]
                priv.append(s)
            for x,y in permutations(priv,2):
                cand=0
                for i in bits(x):
                    if op[i]&y:cand|=1<<i
                need(None,anti|cand,'alternate core')
        if 0 in needs:cuts[needs[0][1]]+=1;return 0
        # The SAT instance has no order/multiplicity bound. If a necessary
        # disjunction is realized by a winning state, branch on an actual
        # winning witness, not on an arbitrary representative of its type.
        with Solver(name='g4') as sv:
            for s in needs:sv.add_clause([i+1 for i in bits(s)])
            f=(1<<n)-1
            for i in range(n):
                no=(f&~(rows[0][i]|rows[1][i]))&~((1<<(i+1))-1)
                for j in bits(no):sv.add_clause([-i-1,-j-1])
            if not sv.solve():cuts['presence UNSAT']+=1;return 0
            if not needs:front.append((path,'no unsatisfied obligations'));return 1
            best=None
            for s in sorted(needs,key=int.bit_count)[:48]:
                c,tag=needs[s]
                live=sum(1<<i for i in bits(s) if sv.solve(assumptions=[i+1]))
                weight=(live.bit_count(),0 if c in O else 1 if c is not None else 2)
                if best is None or weight<best[0]:best=(weight,c,tag,live)
                if weight==(1,0):break
            weight,c,tag,live=best
        if not dep:first.append((tag,weight[0],[hex(int(T[j])) for j in bits(live)]))
        if dep>=6:
            front.append((path,tag,weight[0]));return 1
        decisions[tag]+=1
        for j in bits(live):
            t=int(T[j])
            val=visit(ext(a,t),req+(((c,b),) if c is not None else ()),
                      (T,L),dep+1,path+[hex(t)])
            if val:return val
        return 0
    z=visit(a,tuple(zip(O,range(4,8))),None,0,[])
    print(name,h,{0:'EXCLUDED',1:'frontier',-1:'budget'}[z],
          'levels',dict(counts),'cuts',dict(cuts),'decisions',dict(decisions),
          'first',first,'front',front,flush=True)
start=time.monotonic()
jobs=[('diamond',63),('K4',30),('K4',31),('K4',63)]
for j,(name,h) in enumerate(jobs):
    now=time.monotonic()
    run(name,h,now+max(0,(start+275-now)/(len(jobs)-j)))
```
