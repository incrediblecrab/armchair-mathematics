```python
from itertools import combinations, product
from collections import Counter
import time
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Independent replay with NO minimum-order reductions: in the witness
# component, the robber must also survive if the third cop walks to an
# arbitrary vertex t and parks there while the two guards keep switching.
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

def game(g,k):
    n=len(g);nb=[x|1<<u for u,x in enumerate(g)]
    tab=np.zeros((3,256),dtype=np.uint32)
    for j,row in enumerate(tab):
        for m in range(1,256):
            row[m]=row[m&(m-1)]|nb[8*j+(m&-m).bit_length()-1]
    ns=np.array(nb,dtype=np.uint32);T=np.full((n,)*k,(1<<n)-1,dtype=np.uint32)
    for i in range(k):
        sh=[1]*k;sh[i]=n;T&=~ns.reshape(sh)
    while T.min():
        V=tab[0][T&255]|tab[1][(T>>8)&255]|tab[2][T>>16]
        for dim in range(k):
            V=np.moveaxis(V,dim,0)
            V=np.stack([np.bitwise_and.reduce(V[list(bits(m))],axis=0) for m in nb])
            V=np.moveaxis(V,0,dim)
        R=T&V
        if np.array_equal(R,T):break
        T=R
    return not T.min(),T

def run(f,h,limit):
    end=time.monotonic()+limit;a,b=len(f),len(h);d=a+b;n=24
    full=(1<<n)-1;O=range(d,n);out=full^((1<<d)-1)
    pool=IDPool();s=Solver(name='cadical195');E=[[0]*n for _ in range(n)];fix={}
    one=pool.id();s.add_clause([one]);fix[one]=True
    for u in range(n):E[u][u]=one
    for u,v in combinations(range(n),2):
        x=pool.id();E[u][v]=E[v][u]=x
        if v<d:q=f.has_edge(u,v) if v<a else True if u<a else h.has_edge(u-a,v-a)
        elif u<d and v<2*d:q=v==d+u
        else:continue
        fix[x]=bool(q);s.add_clause([x if q else -x])
    cap=[7-sum(fix.get(E[i][j],False) for j in range(d) if i!=j) for i in range(d)]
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
    def conj(ls):
        t=[]
        for l in ls:
            q=fix.get(abs(l))
            if q is None:t.append(l)
            elif q!=(l>0):return -one
        if len(t)<2:return t[0] if t else one
        z=pool.id()
        for l in t:cl([-z,l])
        return z
    def bound(xs,k):
        if k<0:s.add_clause([])
        elif len(xs)>k:
            for c in CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses:s.add_clause(c)
    for u in range(n):
        xs=[E[u][v] for v in range(n) if u!=v]
        bound([x for x in xs if x not in fix],7-sum(fix.get(x,False) for x in xs))
    for u in range(2*d,n):cl([E[i][u] for i in range(d)])
    bound([E[i][u] for i in range(d) for u in range(2*d,n) if E[i][u] not in fix],
          n-2*d+8*d-2*a*b-24-2*(f.number_of_edges()+h.number_of_edges()))
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(range(d)):
            x,y=E[i][u],E[i][u+1]
            cl(prefix+[-x,y]);q=pool.id();cl([-q,x,y]);cl([-q,-x,-y]);prefix.append(q)

    ij=list(combinations(range(6),2))
    def cut(p):cl([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in ij])
    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        q=fix.get(E[u][v])
        if q is False:continue
        t=yes if q else opt
        t[u]|=1<<v;t[v]|=1<<u
    def seed(p,free,spare):
        if len(p)==6:
            if p[0]<p[-1]:cut(p)
            return
        u=p[-1]
        for v in bits(free&(yes[u]|(opt[u] if spare else 0))):
            seed(p+(v,),free&~(yes[u]|1<<v),spare-(not(yes[u]>>v&1)))
    for u in range(n):seed((u,),full^(1<<u),2)
    pairs=list(product(range(a),range(a,d)))
    U={u:pool.id() for u in O}
    marks={};park={};stat=Counter()
    def addhole(p):
        skip=set(p)|{i for i in range(d) if cap[i]==1 and i not in p and not fix[E[i][p[i>=a]]]}
        allowed=[u for u in O if not any(fix.get(E[z][u]) for z in skip)]
        M=marks[p]={u:pool.id() for u in allowed}
        for u in allowed:
            cl([-M[u],U[u]])
            for z in skip:cl([-M[u],-E[z][u]])
        cl(list(M.values()));bound(list(M.values()),6)
        for u in allowed:
            N={v:conj([M[v],E[u][v]]) for v in allowed if u!=v}
            for v in N:cl([-M[u]]+[z for w,z in N.items() if w!=v])
        for z in range(d):
            if z in skip or fix[E[z][p[z>=a]]]:continue
            cover=pool.id()
            for u in allowed:cl([cover,-M[u],-E[z][u]])
            for u,v in combinations(allowed,2):cl([-cover,-M[u],-M[v],-E[u][v],E[z][u],E[z][v]])
    addhole(pairs[0])
    safe={p:{u:conj([-E[z][u] for z in p]) for u in O} for p in pairs}
    def addpark(t):
        Q=park[t]={u:pool.id() for u in O}
        cl(list(Q.values()))
        for u in O:
            cl([-Q[u],U[u]]);cl([-Q[u],-E[t][u]])
        for p in pairs:
            W={u:conj([Q[u],safe[p][u]]) for u in O}
            for r in O:cl([-Q[r]]+[conj([E[r][u],W[u]]) for u in O])
    S=[{u:pool.id() for u in O} for k in (0,1)]
    placements=[[(x,y,z) for x,y in combinations(range(a),2) for z in range(a,d)],
                [(x,y,z) for x in range(a) for y,z in combinations(range(a,d),2)]]
    for k in (0,1):
        cl(list(S[k].values()))
        for u in O:cl([-S[k][u],U[u]])
        for C in placements[k]:
            W={u:conj([S[1-k][u]]+[-E[i][u] for i in C]) for u in O}
            for r in O:cl([-S[k][r]]+[conj([E[r][u],W[u]]) for u in O])
    def finish(outcome):
        s.delete();return outcome,dict(stat),len(park)
    while time.monotonic()<end:
        s.conf_budget(500);ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();stat['models']+=1;cnt=0
        g=[sum(1<<v for v in range(n) if u!=v and model[E[u][v]-1]>0) for u in range(n)]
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
            path((u,),full^(1<<u))
        stat['p6']+=cnt
        sels={p:[u for u,m in M.items() if model[m-1]>0] for p,M in marks.items()}
        for p,I in sels.items():
            M=marks[p]
            for u in I:
                K=[v for v in I if g[u]>>v&1]
                for L in combinations(K,3):
                    cl([-M[u]]+[-M[w] for w in L]+[-E[u][w] for w in L]);cnt+=1
                for v,w in combinations(K,2):
                    if u<v<w and g[v]>>w&1:
                        cl([-M[u],-M[v],-M[w],-E[u][v],-E[v][w],-E[u][w]]);cnt+=1
        root=sels[pairs[0]][0];reach=todo=1<<root
        while todo:
            z=todo&-todo;todo-=z;new=g[z.bit_length()-1]&out&~reach;reach|=new;todo|=new
        cross=[E[u][v] for u in bits(reach) for v in bits(out^reach)]
        for u in bits(out^reach):
            if model[U[u]-1]>0:cl([-U[root],-U[u]]+cross);cnt+=1
        def chordal(m):
            while m:
                for u in bits(m):
                    K=m&g[u]
                    if all(not(K&~(g[v]|1<<v)) for v in bits(K)):break
                else:return False
                m^=1<<u
            return True
        missing=[p for p in pairs if p not in marks and chordal(reach&~(g[p[0]]|g[p[1]]))]
        if missing:addhole(missing[0]);cnt+=1
        if len(park)<3 or not cnt:
            nb=[m|1<<u for u,m in enumerate(g)]
            def loses(t):
                R=reach&~nb[t]
                while R:
                    R1=R
                    for i,j in pairs:
                        N=0
                        for u in bits(R&~(g[i]|g[j])):N|=nb[u]
                        R1&=N
                    if R==R1:return False
                    R=R1
                return True
            for t in sorted(range(n),key=lambda u:-(g[u]&reach).bit_count()):
                if t not in park and loses(t):addpark(t);cnt+=1;break
        if cnt:continue
        for k in (1,2,3):
            win,T=game(g,k)
            if win:break
        print('completion',g,'U',reach,'cop number',k if win else '>3',flush=True)
        if not win:print('T lex triples',[int(T[i,j,l]) for i in range(n) for j in range(i,n) for l in range(j,n)])
        return finish('completion')
    return finish('timeout')

cases=[('A?','B?'),('A_','B?'),('B?','B?'),('A?','C?'),('B?','C?'),
       ('A?','D??'),('B?','D??'),('C?','D??'),('A?','D]o'),('B?','BG'),
       ('C?','D?C'),('A?','C@'),('A?','BG')]
for f,h in cases:
    print((f,h),run(nx.from_graph6_bytes(f.encode()),nx.from_graph6_bytes(h.encode()),18),flush=True)
```
