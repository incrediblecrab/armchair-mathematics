```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Single end-to-end verification. No previously eliminated masks, P5
# lemma, mandatory extra types, or order bound are inputs.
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
assert len(F6)==360
@lru_cache(None)
def cops(b):
    s=list(CR(range(b),3));return s,{c:i for i,c in enumerate(s)}
def proj(t,q):return sum(((t>>v)&1)<<i for i,v in enumerate(q))
def board(a,old=None):
    b=len(a);cs,ix=cops(b)
    if old is None:
        T=np.arange(1<<b,dtype=np.int32);T=T[T&15!=0];qs=C(range(b),5)
    else:
        T=np.r_[old,old|(1<<(b-1))];qs=(q+(b-1,) for q in C(range(b-1),4))
    ok=np.ones(len(T),bool)
    for q in qs:
        ff=F[code(a,q)]
        if ff.any():ok&=~ff[proj(T,q)]
    T=T[ok];n=len(T);f=(1<<n)-1;fp=(1<<b)-1;full=fp|f<<b
    P=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=proj(T,q);P&=~np.packbits(ff[:,:,u],axis=2,bitorder='little')[:,u,:]
    rows=[[int.from_bytes(x.tobytes(),'little')&f for x in rr] for rr in P]
    op=[v|(pack((T>>i)&1)<<b) for i,v in enumerate(a)]
    op += [int(t)|(v<<b) for t,v in zip(T,rows[1])]
    cl=[v|1<<i for i,v in enumerate(op)]
    moves=[tuple({ix[tuple(sorted(t))] for t in product(*(bits(a[i]|1<<i) for i in c))})
           for c in cs]
    quads=[]
    for q in C(range(b),4):
        k=names.get(code(a,q))
        if k is None:continue
        anti=full
        for i in q:anti&=~cl[i]
        if anti&fp:continue
        qm=sum(1<<v for v in q);priv=[]
        for i in q:
            w=op[i]&~qm
            for j in q:
                if i!=j:w&=~cl[j]
            priv.append((ix[tuple(v for v in q if v!=i)],w))
        quads.append((k,anti,priv))
    no=[f&~(rows[0][i]|rows[1][i])&~((1<<(i+1))-1) for i in range(n)]
    return a,T,op,cl,moves,quads,no

def jobs(name):
    ce=ES[name];core=graph(4,ce)
    aut=[p for p in permutations(range(4)) if code(core,p)==code(core,range(4))]
    H=set();out={}
    for h in range(64):
        sat=hg(h)
        a=graph(8,ce+[(i,4+i) for i in range(4)]+
                [(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
        if any(code(a,q) in F6 for q in C(range(8),6)):continue
        H.add(h)
        if name in ('P4','paw','diamond','claw'):
            d={'P4':1,'paw':0,'diamond':2,'claw':0}[name]
            if sat[d].bit_count()!=3:continue
        else:
            mat=[(0,2),(1,3)] if name=='C4' else [(0,1),(2,3)]
            if not all(sat[x]>>y&1 for x,y in mat):continue
        g=min(code(sat,p) for p in aut)
        out[g]=graph(8,ce+[(i,4+i) for i in range(4)]+
                     [(4+i,4+j) for k,(i,j) in enumerate(E) if g>>k&1])
    return H,out

def game(G,req,allowed,parent,previous):
    a,T,op,cl,M,_,_=G;b=len(a);fp=(1<<b)-1;cs,ix=cops(b)
    full=fp|(allowed<<b)
    L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
    if parent is not None:
        ot,cap=parent;m=b-1;low=(1<<m)-1
        ID={int(t):j for j,t in enumerate(ot)}
        im=np.array(list(range(m))+[m+ID[a[-1]]]+[m+ID[int(t)&low] for t in T])
        for c,w in zip(cops(m)[0],cap):
            raw=w.to_bytes((m+len(ot)+7)//8,'little')
            L[ix[c]] &= pack(np.unpackbits(np.frombuffer(raw,np.uint8),bitorder='little')[im])
    if previous is not None:L=[x&y for x,y in zip(L,previous)]
    rq=[(ix[c],r) for c,r in req]
    while all(L) and all(L[i]>>r&1 for i,r in rq):
        pre={}
        for m in set(L):
            v=0
            for j in bits(m):v|=cl[j]
            pre[m]=v
        R=[pre[m] for m in L];N=L.copy()
        for i,ds in enumerate(M):
            v=L[i]
            for j in ds:
                v&=R[j]
                if not v:break
            N[i]=v
        if N==L:return L
        L=N
    return None

def needs(G,req,allowed,L,excluded):
    if L is None:return {0:(None,'game')}
    a,T,op,cl,M,Q,no=G;b=len(a);fp=(1<<b)-1;full=fp|allowed<<b
    cs,ix=cops(b);N={}
    def need(c,m,tag):
        if m&fp:return
        s=m>>b
        if s not in N or (c is not None and N[s][0] is None):N[s]=(c,tag)
    for c,m in zip(cs,L):need(c,m,'opening')
    for c,r in req:
        for j in M[ix[c]]:need(cs[j],cl[r]&L[j],'reply')
    for i,j in permutations(range(b),2):need(None,full&op[i]&~cl[j],'fold')
    for k,anti,priv in Q:
        anti &= full
        if k in excluded:need(None,anti,'not '+k);continue
        V=[w&L[i] for i,w in priv]
        while all(V):
            U=[sum(1<<x for x in bits(v) if all(i==j or op[x]&w for j,w in enumerate(V)))
               for i,v in enumerate(V)]
            if U==V:break
            V=U
        if not all(V):need(None,anti,'alternate vacancy')
        else:
            for v in V:need(None,anti|v,'alternate vacancy')
    return N
def baseclauses(sv,G):
    for i,m in enumerate(G[-1]):
        for j in bits(m):sv.add_clause([-i-1,-j-1])

def tree(G,req,exc,end,dep,cnt,parent=None):
    if time.monotonic()>end:return False
    cnt[dep]+=1;a,T=G[:2];allow=(1<<len(T))-1;L=None
    with Solver(name='g4') as sv:
        baseclauses(sv,G);seen=set()
        for it in range(5):
            L=game(G,req,allow,parent,L);N=needs(G,req,allow,L,exc)
            if 0 in N:return True
            for s in N:
                if s not in seen:sv.add_clause([i+1 for i in bits(s)]);seen.add(s)
            if not sv.solve():return True
            if it==4:break
            new=sum(1<<i for i in bits(allow) if sv.solve(assumptions=[i+1]))
            if new==allow:break
            allow=new
        if not N or dep>=5:return False
        best=None
        for s in sorted(N,key=int.bit_count)[:80]:
            c,tag=N[s];v=sum(1<<i for i in bits(s) if sv.solve(assumptions=[i+1]))
            w=(v.bit_count(),0 if c in O else 1 if c is not None else 2)
            if best is None or w<best[0]:best=w,c,v
            if w==(1,0):break
    _,c,v=best
    for j in bits(v):
        child=board(extend(a,int(T[j])),T)
        if not tree(child,req+(((c,len(a)),) if c is not None else ()),
                    exc,end,dep+1,cnt,(T,L)):return False
    return True

def conditional(G,req,exc,end):
    a,T=G[:2];n=len(T);low=(1<<len(a))-1
    ID={int(t):j for j,t in enumerate(T)};child={};memo={};seen=set()
    with Solver(name='g4') as sv:
        baseclauses(sv,G);allow=(1<<n)-1
        def analyze(B,guard,parent):
            TT=B[1];ids=[ID[int(t)&low] for t in TT]
            al=sum(1<<i for i,j in enumerate(ids) if allow>>j&1)
            L=game(B,req,al,parent,memo.get(guard))
            for s in needs(B,req,al,L,exc):
                U=frozenset(ids[i]+1 for i in bits(s))
                if guard+1 in U or (guard,U) in seen:continue
                seen.add((guard,U))
                sv.add_clause(([-guard-1] if guard>=0 else [])+list(U))
            if L is not None:memo[guard]=L
            return L
        for _ in range(6):
            L=analyze(G,-1,None)
            if not sv.solve():return True,len(child)
            for j in bits(allow):
                if time.monotonic()>end:return False,len(child)
                if not sv.solve(assumptions=[j+1]):continue
                if j not in child:child[j]=board(extend(a,int(T[j])),T)
                K=analyze(child[j],j,(T,L))
                if not sv.solve():return True,len(child)
                if K is not None:
                    for i,c in enumerate(cops(len(a))[0]):
                        if not K[cops(len(a)+1)[1][c]]>>len(a)&1:
                            L[i]&=~(1<<(len(a)+j))
            allow=sum(1<<i for i in bits(allow) if sv.solve(assumptions=[i+1]))
        return False,len(child)

start=time.monotonic();excluded=set();req=tuple(zip(O,range(4,8)))
schedule=[('P4',22),('paw',38),('diamond',108),('K4',154),('claw',208),('C4',279)]
for name,upto in schedule:
    H,roots=jobs(name);out=[]
    print(name,'raw masks',len(H),'required orbits',sorted(roots),'using',sorted(excluded),flush=True)
    for k,h in enumerate(sorted(roots)):
        now=time.monotonic();end=now+max(0,(start+upto-now)/(len(roots)-k))
        G=board(roots[h]);cnt=Counter();nc=0
        if name in ('claw','C4') or (name,h)==('diamond',43):
            ok,nc=conditional(G,req,excluded,end)
            if not ok and time.monotonic()<end:ok=tree(G,req,excluded,end,0,cnt)
        else:
            ok=tree(G,req,excluded,end,0,cnt)
            if not ok and time.monotonic()<end:ok,nc=conditional(G,req,excluded,end)
        if ok:out.append(h)
        print(' ',h,'excluded' if ok else 'NOT EXCLUDED','root types',len(G[1]),
              'tree nodes',sum(cnt.values()),'conditional children',nc,flush=True)
    if len(out)==len(roots):excluded.add(name)
print('END-TO-END exclusions:',sorted(excluded),'seconds',round(time.monotonic()-start,1),flush=True)
```
