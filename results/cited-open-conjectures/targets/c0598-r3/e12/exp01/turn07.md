```python
from itertools import combinations, product
from collections import Counter
import time
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

def game(g,k):
    n=len(g); nb=[x|1<<u for u,x in enumerate(g)]
    tab=np.zeros(((n+7)//8,256),dtype=np.uint32)
    for j,row in enumerate(tab):
        for m in range(1,256):
            i=8*j+(m&-m).bit_length()-1
            row[m]=row[m&(m-1)]|(nb[i] if i<n else 0)
    ns=np.array(nb,dtype=np.uint32)
    T=np.full((n,)*k,(1<<n)-1,dtype=np.uint32)
    for i in range(k):
        sh=[1]*k;sh[i]=n
        T&=~ns.reshape(sh)
    while T.min():
        V=np.zeros_like(T)
        for j,row in enumerate(tab):V|=row[(T>>(8*j))&255]
        for dim in range(k):
            V=np.moveaxis(V,dim,0)
            V=np.stack([np.bitwise_and.reduce(V[list(bits(m))],axis=0) for m in nb])
            V=np.moveaxis(V,0,dim)
        T1=T&V
        if np.array_equal(T,T1):return False,T
        T=T1
    return True,T

def run(f,h,limit):
    start=time.monotonic();a=len(f);b=len(h);d=a+b;n=24
    ALL=(1<<n)-1;O=ALL^((1<<d)-1)
    pool=IDPool();s=Solver(name='cadical195')
    E=[[0]*n for _ in range(n)];fix={}
    for u,v in combinations(range(n),2):
        x=pool.id();E[u][v]=E[v][u]=x
        if v<d:
            val=f.has_edge(u,v) if v<a else True if u<a else h.has_edge(u-a,v-a)
        elif u<d and v<2*d:val=v==d+u
        else:continue
        fix[x]=bool(val);s.add_clause([x if val else -x])
    cap=[7-sum(fix.get(E[i][j],False) for j in range(d)) for i in range(d)]
    for i in range(d):
        if cap[i]==1:
            for u in range(2*d,n):
                fix[E[i][u]]=False;s.add_clause([-E[i][u]])
    def cl(ls):
        c=[]
        for l in ls:
            q=fix.get(abs(l))
            if q is None:c.append(l)
            elif q==(l>0):return
        s.add_clause(c)
    def bound(xs,k):
        if k<0:s.add_clause([])
        elif len(xs)>k:
            for c in CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                s.add_clause(c)
    for row in E:
        xs=[x for x in row if x];bound([x for x in xs if x not in fix],7-sum(fix.get(x,False) for x in xs))
    for u in range(2*d,n):cl([E[i][u] for i in range(d)])
    # One aggregate counter and one shared IDPool: sum(deg_D(x)-1) on
    # extras is exactly the number of their incidences minus their count.
    bound([E[i][u] for i in range(d) for u in range(2*d,n) if E[i][u] not in fix],
          n-2*d+8*d-2*a*b-24-2*(f.number_of_edges()+h.number_of_edges()))
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(range(d)):
            x,y=E[i][u],E[i][u+1]
            cl(prefix+[-x,y])
            q=pool.id();cl([-q,x,y]);cl([-q,-x,-y]);prefix.append(q)
    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        q=fix.get(E[u][v])
        if q is False:continue
        M=yes if q else opt
        M[u]|=1<<v;M[v]|=1<<u
    IJ=list(combinations(range(6),2))
    def cut(p):
        cl([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in IJ])
    def seed(p,free,spare):
        if len(p)==6:
            if p[0]<p[-1]:cut(p)
            return
        u=p[-1]
        for v in bits(free&(yes[u]|(opt[u] if spare else 0))):
            seed(p+(v,),free&~(yes[u]|1<<v),spare and (yes[u]>>v&1))
    for u in range(n):seed((u,),ALL^(1<<u),1)
    pairs=list(product(range(a),range(a,d)))
    def miss(p):
        return set(p)|{i for i in range(d) if cap[i]==1 and i not in p and not fix[E[i][p[i>=a]]]}
    pairs.sort(key=lambda p:(-len(miss(p)),cap[p[0]]+cap[p[1]],p))
    marks={};neighbors={}
    def addpair(p):
        skip=miss(p)
        allowed=[u for u in range(d,n) if not any(fix.get(E[z][u]) for z in skip)]
        M=marks[p]={u:pool.id() for u in allowed}
        for u in allowed:
            for z in skip:cl([-M[u],-E[z][u]])
        s.add_clause(list(M.values()));bound(list(M.values()),6)
        for u in allowed:
            N=neighbors[p,u]={}
            for v in allowed:
                if u==v:continue
                z=pool.id();N[v]=z;x=E[u][v]
                cl([-z,M[v]]);cl([-z,x]);cl([z,-M[v],-x])
            for v in N:cl([-M[u]]+[z for w,z in N.items() if w!=v])
        for z in range(d):
            if z in skip or fix[E[z][p[z>=a]]]:continue
            cover=pool.id()
            for u in allowed:cl([cover,-M[u],-E[z][u]])
            for u,v in combinations(allowed,2):
                cl([-cover,-M[u],-M[v],-E[u][v],E[z][u],E[z][v]])
    addpair(pairs[0])
    stat=Counter()
    def finish(out):
        s.delete();return out,stat
    while time.monotonic()-start<limit:
        s.conf_budget(500)
        ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();stat['models']+=1;cnt=0
        g=[sum(1<<v for v,x in enumerate(row) if x and model[x-1]>0) for row in E]
        def path(p,free):
            nonlocal cnt
            if len(p)==6:
                if p[0]<p[-1]:cut(p);cnt+=1
                return
            u=p[-1]
            for v in bits(free&g[u]):
                if cnt>=240:return
                path(p+(v,),free&~g[u])
        for u in range(n):
            if cnt>=240:break
            path((u,),ALL^(1<<u))
        stat['p6']+=cnt
        sels={p:[u for u,m in M.items() if model[m-1]>0] for p,M in marks.items()}
        for p,I in sels.items():
            M=marks[p]
            for u in I:
                K=[v for v in I if g[u]>>v&1]
                assert len(K)>=2
                for v,w,x in combinations(K,3):
                    cl([-M[u]]+[-neighbors[p,u][j] for j in (v,w,x)]);cnt+=1
                for v,w in combinations(K,2):
                    if u<v<w and g[v]>>w&1:
                        cl([-M[u],-M[v],-M[w],-E[u][v],-E[v][w],-E[u][w]]);cnt+=1
        first=pairs[0];root=sels[first][0];reach=1<<root;todo=reach
        while todo:
            z=todo&-todo;todo-=z;new=g[z.bit_length()-1]&O&~reach;reach|=new;todo|=new
        cross=[E[u][v] for u in bits(reach) for v in bits(O^reach)]
        for p,I in sels.items():
            for u in I:
                if not(reach>>u&1):
                    cl([-marks[first][root],-marks[p][u]]+cross);cnt+=1
        def chordal(m):
            while m:
                for u in bits(m):
                    K=m&g[u]
                    if all(not(K&~(g[v]|1<<v)) for v in bits(K)):break
                else:return False
                m^=1<<u
            return True
        missing=[p for p in pairs if p not in marks and chordal(reach&~(g[p[0]]|g[p[1]]))]
        if missing:addpair(missing[0]);continue
        if cnt:continue
        assert all(not chordal(reach&~(g[i]|g[j])) for i,j in pairs)
        for k in (1,2,3):
            win,T=game(g,k)
            if win:break
        print('completion',a,b,[code(x) for x in (f,h)],'adjacency',g,'U',reach,
              'cop number',k if win else '>3',flush=True)
        if not win:
            print('T lex sorted triples',[int(T[i,j,l]) for i in range(n) for j in range(i,n) for l in range(j,n)])
        return finish('completion')
    return finish('timeout')

def code(f):return nx.to_graph6_bytes(f,header=False).strip().decode()
atlas=nx.graph_atlas_g()
def profiles(a,b):
    def options(k,o):
        return [f for f in atlas if len(f)==k and max(dict(f.degree()).values())+o+1<=7]
    return [(f,j) for f,j in product(options(a,b), options(b,a))
            if 2*(f.number_of_edges()+j.number_of_edges())<=8*(a+b)-2*a*b-24]
start=time.monotonic()
for a,b,allow in [(2,3,18),(3,3,31),(2,4,36),(3,4,40),(4,5,31),(3,5,44),(2,5,65)]:
    end=time.monotonic()+allow
    fs=profiles(a,b);tot=Counter();status={}
    for l,(f,j) in enumerate(fs):
        if time.monotonic()>=end:break
        out,stat=run(f,j,max(.3,min(12,(end-time.monotonic())/(len(fs)-l)*1.35)))
        status[l]=out;tot.update(stat)
    print((a,b),'of',len(fs),dict(Counter(status.values())),'not excluded',
          [(l,code(f),code(j)) for l,(f,j) in enumerate(fs) if status.get(l)!='UNSAT'],
          'totals',dict(tot),'seconds',round(time.monotonic()-start,1),flush=True)
```
