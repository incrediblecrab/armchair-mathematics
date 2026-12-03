```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

# Independent shortcut for the diamond and K4 branches. Assume only
# the previously excluded dominating P4/paw, not the P5 lemma, the
# parity templates, or any of the earlier surviving transversal lists.
# A diamond needs a star centered at its degree-two core color 2.
# A clique core needs a transversal containing two independent edges
# (choose an edge between colors 0,1 and independently between 2,3).
start=time.monotonic()
E=list(C(range(4),2)); O=[tuple(i for i in range(4) if i!=d) for d in range(4)]
def graph(n,es):
    a=[0]*n
    for i,j in es:a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)
def code(a,q):
    return sum(((a[x]>>y)&1)<<i for i,(x,y) in enumerate(C(q,2)))
def bits(m):
    while m:
        u=m&-m;yield u.bit_length()-1;m-=u
def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")
def ext(a,t):
    b=len(a)
    return tuple(m|(((t>>i)&1)<<b) for i,m in enumerate(a))+(t,)
def graphs(h):return graph(4,[e for j,e in enumerate(E) if h>>j&1])
P4=graph(4,[(0,1),(1,2),(2,3)])
paw=graph(4,[(0,1),(1,2),(2,0),(0,3)])
bad4={code(a,p) for a in [P4,paw] for p in permutations(range(4))}
conn=set()
for h in range(64):
    m=1;a=graphs(h)
    for _ in range(3):
        for v in tuple(bits(m)):m|=a[v]
    if m==15:conn.add(h)
F=np.zeros((1024,32),bool);F2=np.zeros((2,64,16,16),bool);F6=set()
for p in permutations(range(6)):
    a=graph(6,zip(p,p[1:]))
    F6.add(code(a,range(6)))
    F[code(a,range(5)),a[5]&31]=1
    F2[(a[4]>>5)&1,code(a,range(4)),a[4]&15,a[5]&15]=1
@lru_cache(None)
def pr(b,q):
    x=np.arange(1<<b,dtype=np.int32)
    return sum(((x>>v)&1)<<j for j,v in enumerate(q))
@lru_cache(None)
def cops(b):
    cs=list(CR(range(b),3));return cs,{c:i for i,c in enumerate(cs)}
def envelope(a,old=None):
    b=len(a);T=np.arange(1<<b,dtype=np.int32);ok=T&15!=0
    if old is not None:
        ok&=np.isin(T&((1<<(b-1))-1),old)
        qs=(q+(b-1,) for q in C(range(b-1),4))
    else:qs=C(range(b),5)
    for q in qs:
        h=code(a,q)
        if F[h].any():ok&=~F[h,pr(b,q)]
    T=T[ok];n=len(T);f=(1<<n)-1
    P=np.full((2,n,(n+7)//8),255,np.uint8)
    for q in C(range(b),4):
        ff=F2[:,code(a,q)]
        if ff.any():
            u=pr(b,q)[T]
            P&=~np.packbits(ff[:,:,u],axis=2,bitorder='little')[:,u,:]
    rows=[[int.from_bytes(x.tobytes(),'little')&f for x in rr] for rr in P]
    op=[m|(pack((T>>i)&1)<<b) for i,m in enumerate(a)]
    op += [int(t)|(p<<b) for t,p in zip(T,rows[1])]
    cl=[m|1<<i for i,m in enumerate(op)]
    co=[(((1<<(b+n))-1)^cl[i]) for i in range(b)]
    co += [(((1<<b)-1)^int(t))|(p<<b) for t,p in zip(T,rows[0])]
    cs,ix=cops(b);step=[tuple(bits(m|1<<i)) for i,m in enumerate(a)]
    M=[tuple({ix[tuple(sorted(t))] for t in product(*(step[i] for i in c))}) for c in cs]
    return a,T,op,cl,co,M
def jobs(name):
    ce=E if name=='K4' else E[:-1];g=graph(4,ce)
    aut=[p for p in permutations(range(4)) if code(g,p)==code(g,range(4))]
    out={}
    for h in range(64):
        sat=graphs(h)
        if name=='diamond' and sat[2].bit_count()!=3:continue
        if name=='K4' and not(sat[0]&2 and sat[2]&8):continue
        rep=min(code(sat,p) for p in aut)
        if rep in out:continue
        a=graph(8,ce+[(i,4+i) for i in range(4)]
                +[(4+i,4+j) for k,(i,j) in enumerate(E) if rep>>k&1])
        if all(code(a,q) not in F6 for q in C(range(8),6)):out[rep]=a
    return sorted(out.items())

def run(name,h,root,stop):
    g=envelope(root);T0=g[1];n=len(T0);ID={int(t):j for j,t in enumerate(T0)}
    sv=Solver(name="g4");seen=set();count=Counter();children={};memo={}
    def add(guard,S,tag):
        if guard>=0 and S>>guard&1:return
        key=(guard,S)
        if key in seen:return
        seen.add(key);count[tag]+=1
        sv.add_clause(([-guard-1] if guard>=0 else [])+[i+1 for i in bits(S)])
    for i,j in C(range(n),2):
        if not (g[2][8+i]|g[4][8+i])>>(8+j)&1:sv.add_clause([-i-1,-j-1])
    req=list(zip(O,range(4,8)))
    def analyze(G,guard,allow,parent):
        a,T,op,cl,co,M=G;b=len(a);fp=(1<<b)-1;cs,ix=cops(b)
        ids=[ID[int(t)&255] for t in T]
        valid=sum(1<<j for j,k in enumerate(ids) if allow>>k&1)
        full=fp|(valid<<b)
        tr=[1<<k for k in ids]
        @lru_cache(None)
        def project(m):
            r=0
            for j in bits(m):r|=tr[j]
            return r
        def need(m,tag):
            if m&fp:return True
            add(guard,project(m>>b),tag);return bool(m)
        for i,j in permutations(range(b),2):
            if not need(full&op[i]&co[j],'fold'):return None
        for q in C(range(b),4):
            hq=code(a,q)
            if hq not in conn:continue
            anti=full
            for i in q:anti&=co[i]
            if anti&fp:continue
            if hq in bad4:
                if not need(anti,'excluded core'):return None
                continue
            # If q dominates then every pair of private classes must
            # have an edge. Endpoints of such an edge are existential.
            priv=[]
            for i in q:
                S=full&op[i]
                for j in q:
                    if i!=j:S&=co[j]
                priv.append(S&~sum(1<<v for v in q))
            for U,W in C(priv,2):
                z=0
                for i in bits(U):
                    if op[i]&W:z|=1<<i
                if not need(anti|z,'alternate core private edge'):return None
                z=0
                for i in bits(W):
                    if op[i]&U:z|=1<<i
                if not need(anti|z,'alternate core private edge'):return None
        L=[full&~(cl[i]|cl[j]|cl[k]) for i,j,k in cs]
        if parent is not None:
            image=np.array(list(range(8))+[8+guard]+[8+j for j in ids])
            for c,w in zip(cops(8)[0],parent):
                raw=w.to_bytes((n+15)//8,"little")
                L[ix[c]] &= pack(np.unpackbits(np.frombuffer(raw,np.uint8),bitorder="little")[image])
        if guard in memo:L=[v&w for v,w in zip(L,memo[guard])]
        while True:
            if not all(L) or any(not L[ix[c]]>>r&1 for c,r in req):
                add(guard,0,'game contradiction');return None
            pre={}
            for m in set(L):
                w=0
                for i in bits(m):w|=cl[i]
                pre[m]=w
            P=[pre[w] for w in L];N=L.copy()
            for i,ds in enumerate(M):
                w=L[i]
                for k in ds:
                    w&=P[k]
                    if not w:break
                N[i]=w
            if N==L:break
            L=N
        for m in L:need(m,'opening')
        for c,r in req:
            for j in M[ix[c]]:need(L[j]&cl[r],'reply')
        memo[guard]=L
        return L
    allow=(1<<n)-1;last=None;rounds=0
    for rnd in range(10):
        if time.monotonic()>stop or not sv.solve():break
        L=analyze(g,-1,allow,None)
        if L is None or not sv.solve():break
        for j in bits(allow):
            if time.monotonic()>stop or not sv.solve():break
            if not sv.solve(assumptions=[j+1]):continue
            if j not in children:children[j]=envelope(ext(root,int(T0[j])),T0)
            K=analyze(children[j],j,allow,L)
            if K is not None:
                for i,c in enumerate(cops(8)[0]):
                    if not K[cops(9)[1][c]]&256:L[i]&=~(1<<(8+j))
        if not sv.solve():break
        allow=sum(1<<j for j in bits(allow) if sv.solve(assumptions=[j+1]))
        rounds+=1
        metric=(len(seen),allow,sum(m.bit_count() for l in memo.values() for m in l))
        if last==metric:break
        last=metric
    result=not sv.solve()
    print(name,h,'UNSAT' if result else 'unresolved','types',n,'children',len(children),
          'rounds',rounds,'conditional clauses',dict(count),flush=True)
    sv.delete();return result
todo=[(name,h,a) for name in ('diamond','K4') for h,a in jobs(name)]
print("independent mandatory-pattern orbit jobs",[(name,h) for name,h,_ in todo],flush=True)
for k,(name,h,a) in enumerate(todo):
    now=time.monotonic()
    run(name,h,a,now+max(0,(start+275-now)/(len(todo)-k)))
```
