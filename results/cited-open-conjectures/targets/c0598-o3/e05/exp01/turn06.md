```python
import ctypes as ct
import itertools as it
import time
from pathlib import Path
from functools import lru_cache
from collections import Counter
import numpy as np

# A minimum-order counterexample cannot have an off-core vertex v and
# another vertex w satisfying N(v)-{w} <= N(w). Shadow v by w in G-v.
# If a cop catches the shadow while the robber is on v, that cop holds
# w: every exit other than staying on v is guarded. A second cop walks
# to v. This also handles nonadjacent v,w.
#
# Count extension requirements on pairs of arbitrary extra types, not
# just marked types. A solution must assign a compatible (edge/nonedge)
# relation to EVERY pair of present vertices. For each required witness,
# propagate through all present pins simultaneously.

E=list(it.combinations(range(4),2))
O=[tuple(j for j in range(4) if j!=i) for i in range(4)]
cores={'claw':[(0,1),(0,2),(0,3)],'C4':[(0,1),(1,2),(2,3),(3,0)],
       'diamond':E[:-1],'K4':E}
reps={'claw':[7,31,63],'C4':[19,31,63],'diamond':[1,7,31,43,45,63],
      'K4':[0,7,30,31,63]}
def graph(n,edges):
    a=[0]*n
    for i,j in edges:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def enc(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(it.combinations(q,2)))
def hg(h):
    return graph(4,[e for j,e in enumerate(E) if h>>j&1])
P4=graph(4,[(0,1),(1,2),(2,3)])
paw=graph(4,[(0,1),(1,2),(2,0),(0,3)])
shortbad={enc(g,p) for g in (P4,paw) for p in it.permutations(range(4))}
p5={enc(graph(5,zip(p,p[1:])),range(5)) for p in it.permutations(range(5))}
F=np.zeros((1024,32),bool)
F2=np.zeros((2,64,16,16),bool)
for p in it.permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F[enc(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,enc(a,range(4)),a[4]&15,a[5]&15]=1
Fa=F.any(axis=1)
def bitset(row):
    return int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u
@lru_cache(maxsize=2400)
def projection(b,q):
    x=np.arange(1<<b,dtype=np.int32)
    return sum(((x>>v)&1)<<i for i,v in enumerate(q))
@lru_cache(None)
def tuples(b):
    cs=list(it.combinations_with_replacement(range(b),3))
    return cs,{c:i for i,c in enumerate(cs)}
def extra(a,old=None):
    b=len(a)
    if old is None:
        good=(np.arange(1<<b)&15)!=0
        qs=it.combinations(range(b),5)
    else:
        good=np.zeros(1<<b,bool);good[old]=True;good[old+(1<<(b-1))]=True
        qs=(q+(b-1,) for q in it.combinations(range(b-1),4))
    for q in qs:
        h=enc(a,q)
        if Fa[h]:good&=~F[h,projection(b,q)]
    return np.flatnonzero(good).astype(np.int32)
def extend(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
def hset(name):
    a=graph(4,cores[name])
    return {enc(hg(h),p) for h in reps[name] for p in it.permutations(range(4))
            if enc(a,p)==enc(a,range(4))}

# Use the earlier engine if this interpreter shares its task artifacts.
# The Python fallback computes the same recurrence.
so=Path('/tmp/vacancy_tree_obtmk7fo/t.so')
fast=so.is_file()
if fast:
    lib=ct.CDLL(str(so));lib.init()
    ptr=lambda a:a.ctypes.data_as(ct.c_void_p)
    lib.solve.argtypes=[ct.c_int,ct.c_void_p,ct.c_int,ct.c_void_p,ct.c_void_p]
def solve(a,T,V):
    b=len(a)
    if fast:
        aa=np.asarray(a,np.int32)
        lib.solve(b,ptr(aa),len(T),ptr(T),ptr(V))
        return
    cs,ix=tuples(b)
    P=np.ones((len(T),len(T)),bool)
    for q in it.combinations(range(b),4):
        ff=F2[1,enc(a,q)]
        if ff.any():
            u=projection(b,q)[T]
            P&=~ff[u[:,None],u[None,:]]
    B=[m|1<<j|bitset((T>>j)&1)<<b for j,m in enumerate(a)]
    B+=[int(t)|1<<(b+j)|bitset(row)<<b for j,(row,t) in enumerate(zip(P,T))]
    L=[bitset(row)&~(B[i]|B[j]|B[k]) for row,(i,j,k) in zip(V,cs)]
    M=[{ix[tuple(sorted(t))] for t in it.product(*(bits(a[v]|1<<v) for v in c))}
       for c in cs]
    while True:
        pre={}
        for m in set(L):
            v=0
            for j in bits(m):v|=B[j]
            pre[m]=v
        new=L.copy()
        for i,ds in enumerate(M):
            for d in ds:
                new[i]&=pre[L[d]]
                if not new[i]:break
        if new==L:break
        L=new
    for j,m in enumerate(L):
        V[j]=np.fromiter((m>>i&1 for i in range(V.shape[1])),np.uint8)
def make(a,req,H,parent):
    b=len(a);cs,ix=tuples(b)
    T=extra(a,None if parent is None else parent[1])
    V=np.ones((len(cs),b+len(T)),np.uint8)
    if parent is not None:
        oa,ot,ov=parent
        m=b-1
        ids=np.r_[np.arange(m),m+np.searchsorted(ot,a[-1]),
                  m+np.searchsorted(ot,T&((1<<m)-1))]
        V[[ix[c] for c in tuples(m)[0]],:]=ov[:,ids]
    marks=[[v for c,v in req if c==o] for o in O]
    for q in it.product(*marks):
        h=enc(a,q)
        if h not in H:return None
        for d,o in enumerate(O):
            aux=h
            for j,(u,v) in enumerate(E):
                if d in (u,v):aux&=~(1<<j)
            ts=np.full(len(T),aux,np.int32);pi=np.full(b,aux,np.int32)
            for j,(u,v) in enumerate(E):
                if d in (u,v):
                    k=q[u+v-d]
                    ts|=((T>>k)&1)<<j
                    pi|=np.array([((m>>k)&1)<<j for m in a])
            V[ix[o],b:]&=np.isin(ts,list(H));V[ix[o],:b]&=np.isin(pi,list(H))
    solve(a,T,V)
    return (a,T,V) if all(V[ix[c],v] for c,v in req) else None

def obligation(st,req):
    a,T,V=st;b=len(a);cs,ix=tuples(b);best=None;score=(10**9,10**9)
    B=np.array([m|1<<i for i,m in enumerate(a)])
    def propose(c,W,tag,priority):
        nonlocal score,best
        k=(len(W),priority)
        if k<score:score=k;best=c,W,tag
    def must(cc,ps,xs):
        no=np.flatnonzero(~V[cc,:b][:,ps].any(axis=1))
        if not len(no):return
        cc=cc[no];W=V[cc,b:][:,xs];nn=W.sum(axis=1)
        for j in np.flatnonzero(nn==nn.min()):
            c=cs[cc[j]];propose(c,T[xs[W[j].astype(bool)]],"state",0 if c in O else 1)
    pp=np.arange(b);xx=np.arange(len(T))
    must(np.arange(len(cs)),pp,xx)
    for c,r in req:
        cc=np.array(sorted({ix[tuple(sorted(e))] for e in it.product(*(bits(int(B[v])) for v in c))}))
        must(cc,pp[(int(B[r])>>pp)&1!=0],xx[(T>>r)&1!=0])
    # Each P4/paw must fail to dominate (earlier arbitrary-order
    # exclusions), and every induced P5 must miss a nonadjacent pair
    # (prior research log). Pin a necessary extra only if none of the
    # existing vertices already witnesses the obstruction.
    full=(1<<b)-1
    for k,S in ((4,shortbad),(5,p5)):
        for q in it.combinations(range(b),k):
            if enc(a,q) not in S:continue
            u=0
            for v in q:u|=int(B[v])
            anti=full^u
            if k==4 and anti:continue
            if k==5 and any(anti&~int(B[v]) for v in bits(anti)):continue
            D=sum(1<<v for v in q)
            propose(None,T[(T&D)==0],"anti"+str(k),3)
    for v in range(4,b):
        for w in range(b):
            if v==w or a[v]&~int(B[w]):continue
            propose(None,T[((T>>v)&1!=0)&((T>>w)&1==0)],"fold",2)
    return best

def explore(name,h,limit,seconds):
    H=hset(name);a=graph(8,cores[name]+[(j,4+j) for j in range(4)]
                        +[(4+i,4+j) for k,(i,j) in enumerate(E) if h>>k&1])
    req=tuple(zip(O,range(4,8)))
    t0=time.monotonic();cnt=Counter();deep=0;front=None;cuts=Counter()
    def visit(a,req,parent,dep,path):
        nonlocal deep,front
        if time.monotonic()-t0>=seconds:return -1
        cnt[dep]+=1;deep=max(deep,dep)
        st=make(a,req,H,parent)
        if st is None:return 0
        ob=obligation(st,req)
        if ob is not None and len(ob[1])==0:
            cuts[ob[2]]+=1;return 0
        if ob is None or dep==limit:
            front=(list(map(hex,path)),len(st[1]),None if ob is None else (ob[2],len(ob[1])))
            return 1
        c,ts,_=ob
        for t in ts:
            verdict=visit(extend(a,int(t)),req+(((c,len(a)),) if c is not None else ()),
                          st,dep+1,path+[int(t)])
            if verdict:return verdict
        return 0
    v=visit(a,req,None,0,[])
    print(name,h,{0:"EXCLUDED",1:"frontier",-1:"budget"}[v],"levels",list(sorted(cnt.items())),
          "cuts",dict(cuts),"front",front,flush=True)

print("native game engine:",fast,flush=True)
start=time.monotonic()
jobs=[(n,h) for n in ('claw','C4','diamond','K4') for h in reps[n]]
for j,(n,h) in enumerate(jobs):
    budget=max(0,(start+275-time.monotonic())/(len(jobs)-j))
    explore(n,h,6 if fast else 4,budget)
```
