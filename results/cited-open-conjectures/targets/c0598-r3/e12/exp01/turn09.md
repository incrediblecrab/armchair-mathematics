```python
from itertools import combinations, product
from collections import Counter
import time
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

# A necessary additional test on the SAME witness component: leave all
# three cops on D. Every 2A+1B placement can move to every 1A+2B
# placement and conversely. Compute the alternating escape relation
# existentially, sharing all its edges with the rectangle witnesses.
def run(f,h,limit):
    start=time.monotonic();a=len(f);b=len(h);d=a+b;n=24;O=range(d,n)
    FULL=(1<<n)-1;OUT=FULL^((1<<d)-1)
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
    one=pool.id();s.add_clause([one]);fix[one]=True
    for u in range(n):E[u][u]=one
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
            for c in CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses:s.add_clause(c)
    for i,row in enumerate(E):
        xs=[x for j,x in enumerate(row) if i!=j]
        bound([x for x in xs if x not in fix],7-sum(fix.get(x,False) for x in xs))
    for u in range(2*d,n):cl([E[i][u] for i in range(d)])
    bound([E[i][u] for i in range(d) for u in range(2*d,n) if E[i][u] not in fix],
          n-2*d+8*d-2*a*b-24-2*(f.number_of_edges()+h.number_of_edges()))
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(range(d)):
            x,y=E[i][u],E[i][u+1]
            cl(prefix+[-x,y])
            q=pool.id();cl([-q,x,y]);cl([-q,-x,-y]);prefix.append(q)

    # A witness literal need only imply its conjunction.
    def wit(ls):
        t=[]
        for l in ls:
            q=fix.get(abs(l))
            if q is None:t.append(l)
            elif q!=(l>0):return -one
        if len(t)<2:return t[0] if t else one
        z=pool.id()
        for l in t:cl([-z,l])
        return z
    for u,v in product(range(n),repeat=2):
        if u==v:continue
        L=[(E[u][w],-E[v][w]) for w in range(n) if w not in (u,v)]
        if any(fix.get(x) is True and fix.get(-y) is False for x,y in L):continue
        cl([wit(t) for t in L])

    # Common nonempty component label: only impose actual connectivity
    # lazily. The same label contains all cycle and game witnesses.
    U={u:pool.id() for u in O}
    S=[{u:pool.id() for u in O} for _ in (0,1)]
    placements=[
        [(x,y,z) for x,y in combinations(range(a),2) for z in range(a,d)],
        [(x,y,z) for x in range(a) for y,z in combinations(range(a,d),2)]]
    for k in (0,1):
        cl(list(S[k].values()))
        for w in O:cl([-S[k][w],U[w]])
        for trip in placements[k]:
            Z={w:wit([S[1-k][w]]+[-E[i][w] for i in trip]) for w in O}
            for r in O:
                cl([-S[k][r]]+[wit([z,E[r][w]]) for w,z in Z.items() if z!=-one])
    pairs=list(product(range(a),range(a,d)))
    def miss(p):
        return set(p)|{i for i in range(d) if cap[i]==1 and i not in p and not fix[E[i][p[i>=a]]]}
    pairs.sort(key=lambda p:(-len(miss(p)),cap[p[0]]+cap[p[1]],p))
    marks={}
    def addpair(p):
        skip=miss(p)
        allowed=[u for u in O if not any(fix.get(E[z][u]) for z in skip)]
        M=marks[p]={u:pool.id() for u in allowed}
        for u in allowed:
            cl([-M[u],U[u]])
            for z in skip:cl([-M[u],-E[z][u]])
        cl(list(M.values()));bound(list(M.values()),6)
        for u in allowed:
            N={v:wit([M[v],E[u][v]]) for v in allowed if u!=v}
            for v in N:cl([-M[u]]+[z for w,z in N.items() if w!=v])
        for z in range(d):
            if z in skip or fix[E[z][p[z>=a]]]:continue
            cover=pool.id()
            for u in allowed:cl([cover,-M[u],-E[z][u]])
            for u,v in combinations(allowed,2):
                cl([-cover,-M[u],-M[v],-E[u][v],E[z][u],E[z][v]])
    addpair(pairs[0])

    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        q=fix.get(E[u][v])
        if q is False:continue
        L=yes if q else opt
        L[u]|=1<<v;L[v]|=1<<u
    IJ=list(combinations(range(6),2))
    def cut(p):
        cl([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in IJ])
    def seed(p,free,spare):
        if len(p)==6:
            if p[0]<p[-1]:cut(p)
            return
        u=p[-1]
        for v in bits(free&(yes[u]|(opt[u] if spare else 0))):
            seed(p+(v,),free&~(yes[u]|1<<v),spare-(not(yes[u]>>v&1)))
    for u in range(n):seed((u,),FULL^(1<<u),2)
    stat=Counter()
    def finish(out):
        s.delete();return out,dict(stat),round(time.monotonic()-start,2)
    while time.monotonic()-start<limit:
        s.conf_budget(500)
        ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();stat['models']+=1;cnt=0
        g=[sum(1<<v for v,x in enumerate(row) if v!=u and model[x-1]>0) for u,row in enumerate(E)]
        def path(p,free):
            nonlocal cnt
            if len(p)==6:
                if p[0]<p[-1]:cut(p);cnt+=1
                return
            u=p[-1]
            for v in bits(free&g[u]):
                if cnt>=400:return
                path(p+(v,),free&~g[u])
        for u in range(n):
            if cnt>=400:break
            path((u,),FULL^(1<<u))
        stat['p6']+=cnt
        sels={p:[u for u,m in M.items() if model[m-1]>0] for p,M in marks.items()}
        for p,I in sels.items():
            M=marks[p]
            for u in I:
                K=[v for v in I if g[u]>>v&1]
                assert len(K)>=2
                for L in combinations(K,3):
                    cl([-M[u]]+[-M[w] for w in L]+[-E[u][w] for w in L]);cnt+=1
                for v,w in combinations(K,2):
                    if u<v<w and g[v]>>w&1:
                        cl([-M[u],-M[v],-M[w],-E[u][v],-E[v][w],-E[u][w]]);cnt+=1
        root=sels[pairs[0]][0];reach=todo=1<<root
        while todo:
            z=todo&-todo;todo-=z;new=g[z.bit_length()-1]&OUT&~reach;reach|=new;todo|=new
        cross=[E[u][v] for u in bits(reach) for v in bits(OUT^reach)]
        for u in bits(OUT^reach):
            if model[U[u]-1]>0:
                cl([-U[root],-U[u]]+cross);cnt+=1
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
        # Exact unrestricted solver; passes and repetitions are included.
        import numpy as np
        nb=[x|1<<u for u,x in enumerate(g)]
        tab=np.zeros((3,256),dtype=np.uint32)
        for j,row in enumerate(tab):
            for m in range(1,256):
                row[m]=row[m&(m-1)]|nb[8*j+(m&-m).bit_length()-1]
        ns=np.array(nb,dtype=np.uint32)
        for k in (1,2,3):
            T=np.full((n,)*k,FULL,dtype=np.uint32)
            for i in range(k):
                sh=[1]*k;sh[i]=n;T&=~ns.reshape(sh)
            while T.min():
                V=tab[0][T&255]|tab[1][(T>>8)&255]|tab[2][T>>16]
                for dim in range(k):
                    V=np.moveaxis(V,dim,0)
                    V=np.stack([np.bitwise_and.reduce(V[list(bits(m))],axis=0) for m in nb])
                    V=np.moveaxis(V,0,dim)
                T1=T&V
                if np.array_equal(T,T1):break
                T=T1
            if not T.min():break
        print('completion',g,'U',reach,'cop number',k if not T.min() else '>3',flush=True)
        if T.min():print('T lex triples',[int(T[i,j,l]) for i in range(n) for j in range(i,n) for l in range(j,n)])
        return finish('completion')
    return finish('timeout')

cases=[('C?','D??'),('C?','D?C'),('B?','D??'),('B?','D?C'),
       ('A?','D??'),('A?','D?C'),('A?','Dg?'),('A?','DOC'),('A_','D??'),
       ('A?','B?'),('A_','B?'),('B?','B?'),('B?','BG'),('B?','Bo'),
       ('A?','C?'),('A?','C@'),('A?','CF'),('A_','C?'),('B?','C?'),('B?','C@'),
       ('B?','C`'),('B?','CF'),('BG','C?'),('BG','C@')]
stop=time.monotonic()+275
for j,(f,h) in enumerate(cases):
    t=stop-time.monotonic()
    if t<=0:break
    print((f,h),run(nx.from_graph6_bytes(f.encode()),nx.from_graph6_bytes(h.encode()),
                    min(24,t/(len(cases)-j)*1.35)),flush=True)
```
