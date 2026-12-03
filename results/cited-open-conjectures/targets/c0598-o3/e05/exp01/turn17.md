```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Fresh proof search: no imported transversal masks, P5 premise, forced
# types or game caps. An alternate four-set Q might fail to dominate.
# If it does dominate, all four of its vacancy classes must survive the
# neighbor-pruning fixed point, even when Q is not the distinguished core.
E=list(C(range(4),2)); O=[tuple(i for i in range(4) if i!=d) for d in range(4)]
ES={'P4':[(0,1),(1,2),(2,3)],'paw':[(0,1),(1,2),(2,0),(0,3)],
    'diamond':E[:-1],'K4':E,'claw':[(0,1),(0,2),(0,3)],
    'C4':[(0,1),(1,2),(2,3),(3,0)]}
def graph(n,ee):
    a=[0]*n
    for i,j in ee:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def hg(h):return graph(4,[e for j,e in enumerate(E) if h>>j&1])
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder='little').tobytes(),'little')
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
names={code(graph(4,ee),p):name for name,ee in ES.items() for p in permutations(range(4))}
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool);F6=set()
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F6.add(code(a,range(6)))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
@lru_cache(None)
def cops(b):
    s=list(CR(range(b),3));return s,{c:i for i,c in enumerate(s)}
def proj(t,q):return sum(((t>>v)&1)<<i for i,v in enumerate(q))
def board(a,old):
    b=len(a)
    if old is None:
        T=np.arange(1<<b,dtype=np.int32);T=T[T&15!=0]
        qs=C(range(b),5)
    else:
        T=np.r_[old,old|(1<<(b-1))]
        qs=(q+(b-1,) for q in C(range(b-1),4))
    ok=np.ones(len(T),bool)
    for q in qs:
        ff=F[code(a,q)]
        if ff.any():ok &= ~ff[proj(T,q)]
    T=T[ok];n=len(T);f=(1<<n)-1
    P=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=proj(T,q)
            P &= ~np.packbits(ff[:,:,u],axis=2,bitorder='little')[:,u,:]
    rows=[[int.from_bytes(x.tobytes(),'little')&f for x in rr] for rr in P]
    op=[v|(pack((T>>i)&1)<<b) for i,v in enumerate(a)]
    op += [int(t)|(v<<b) for t,v in zip(T,rows[1])]
    cl=[v|1<<i for i,v in enumerate(op)]
    return T,op,cl,rows
@lru_cache(None)
def roots(name):
    ce=ES[name];core=graph(4,ce)
    aut=[p for p in permutations(range(4)) if code(core,p)==code(core,range(4))]
    H=set();jobs={}
    for h in range(64):
        sat=hg(h)
        a=graph(8,ce+[(i,4+i) for i in range(4)]
                +[(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
        if any(code(a,q) in F6 for q in C(range(8),6)):continue
        H.add(h)
        if name in ('P4','paw','diamond','claw'):
            d={'P4':1,'paw':0,'diamond':2,'claw':0}[name]
            if sat[d].bit_count()!=3:continue
        else:
            matching=[(0,2),(1,3)] if name=='C4' else [(0,1),(2,3)]
            if not all(sat[x]>>y&1 for x,y in matching):continue
        rep=min(code(sat,p) for p in aut)
        jobs[rep]=None
    return H,sorted(jobs)
def search(name,h,excluded,end,maxdep=5):
    H,jobs=roots(name)
    a=graph(8,ES[name]+[(j,4+j) for j in range(4)]
            +[(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
    counts=Counter();cuts=Counter();fr=[];path=[]
    def visit(a,req,parent,dep):
        if time.monotonic()>=end:return -1
        counts[dep]+=1;b=len(a);fp=(1<<b)-1;cs,ix=cops(b)
        T,op,cl,rows=board(a,None if parent is None else parent[0]);n=len(T)
        full=(1<<(n+b))-1
        L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
        if parent is not None:
            old,cap=parent;m=b-1;low=(1<<m)-1
            id0={int(t):j for j,t in enumerate(old)}
            im=np.array(list(range(m))+[m+id0[a[-1]]]+[m+id0[int(t)&low] for t in T])
            for c,w in zip(cops(m)[0],cap):
                raw=w.to_bytes((m+len(old)+7)//8,'little')
                L[ix[c]] &= pack(np.unpackbits(np.frombuffer(raw,np.uint8),bitorder='little')[im])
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
        quads=[]
        for q in C(range(b),4):
            k=names.get(code(a,q))
            if k is None:continue
            anti=full
            for i in q:anti&=~cl[i]
            if anti&fp:continue
            qmask=sum(1<<v for v in q)
            priv=[]
            for i in q:
                s=op[i]&~qmask
                for j in q:
                    if i!=j:s&=~cl[j]
                priv.append(s)
            quads.append((k,anti,priv))
        qreq=[(ix[c],r) for c,r in req]
        with Solver(name='g4') as sv:
            f=(1<<n)-1
            for i in range(n):
                no=f&~(rows[0][i]|rows[1][i])&~((1<<(i+1))-1)
                for j in bits(no):sv.add_clause([-i-1,-j-1])
            allow=f;seen=set()
            for rnd in range(4):
                full=fp|(allow<<b)
                L=[m&full for m in L]
                while True:
                    if not all(L) or any(not L[c]>>r&1 for c,r in qreq):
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
                for i,r in qreq:
                    for j in M[i]:need(cs[j],cl[r]&L[j],'reply')
                for i,j in permutations(range(b),2):
                    need(None,full&op[i]&~cl[j],'fold')
                for k,anti,priv in quads:
                    anti &= full
                    if k in excluded:need(None,anti,'not '+k);continue
                    V=[w&full for w in priv]
                    while all(V):
                        U=[sum(1<<x for x in bits(v) if all(i==j or op[x]&w
                               for j,w in enumerate(V))) for i,v in enumerate(V)]
                        if U==V:break
                        V=U
                    if not all(V):need(None,anti,'alternate vacancy');continue
                    for v in V:need(None,anti|v,'alternate vacancy')
                if 0 in needs:cuts[needs[0][1]]+=1;return 0
                for s in needs:
                    if s not in seen:
                        sv.add_clause([i+1 for i in bits(s)]);seen.add(s)
                if not sv.solve():cuts['presence UNSAT']+=1;return 0
                if rnd==3:break
                # Failed literals only; this deliberately does not choose
                # one arbitrary SAT assignment as the true type population.
                new=0
                for i in bits(allow):
                    if sv.solve(assumptions=[i+1]):new|=1<<i
                if new==allow:break
                allow=new
            best=None
            for s in sorted(needs,key=int.bit_count)[:80]:
                c,tag=needs[s]
                live=sum(1<<i for i in bits(s) if sv.solve(assumptions=[i+1]))
                weight=(live.bit_count(),0 if c in O else 1 if c is not None else 2)
                if best is None or weight<best[0]:best=(weight,c,tag,live)
                if weight==(1,0):break
        if best is None or dep>=maxdep:
            fr.append((path.copy(),None if best is None else best[:3]));return 1
        weight,c,tag,live=best
        for j in bits(live):
            t=int(T[j]);path.append(hex(t))
            v=visit(extend(a,t),req+(((c,b),) if c is not None else ()),(T,L),dep+1)
            path.pop()
            if v:return v
        return 0
    z=visit(a,tuple(zip(O,range(4,8))),None,0)
    print(name,h,{0:'EXCLUDED',1:'frontier',-1:'budget'}[z],dict(counts),dict(cuts),
          'first frontier',fr,flush=True)
    return z==0

start=time.monotonic();excluded=set()
# The two foundational branches get priority. In the later branches
# incorporate only core-type exclusions completed in THIS run.
schedule=[('P4',65),('paw',125),('diamond',205),('K4',275)]
for name,upto in schedule:
    H,jobs=roots(name);done=[]
    print(name,'raw P6-free labeled masks',len(H),'mandatory orbit jobs',jobs,
          'previously excluded',sorted(excluded),flush=True)
    for j,h in enumerate(jobs):
        now=time.monotonic()
        if now>=start+upto:break
        if search(name,h,excluded,now+(start+upto-now)/(len(jobs)-j)):done.append(h)
    if len(done)==len(jobs):excluded.add(name)
    print(name,'jobs not excluded in fresh search',sorted(set(jobs)-set(done)),flush=True)
```

