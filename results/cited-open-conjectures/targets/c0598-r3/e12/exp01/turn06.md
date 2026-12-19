```python
from itertools import combinations, product
from collections import Counter
import time
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z

def game(g,k):
    n=len(g); nb=[m|1<<u for u,m in enumerate(g)]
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

def test(F,J,seconds):
    end=time.monotonic()+seconds
    a,b=len(F),len(J);d=a+b;n=24;ALL=(1<<n)-1;O=ALL^((1<<d)-1)
    pool=IDPool();s=Solver(name='cadical195')
    E=[[0]*n for _ in range(n)];fix={}
    for u,v in combinations(range(n),2):
        x=pool.id();E[u][v]=E[v][u]=x
        if v<d:
            val=F.has_edge(u,v) if v<a else True if u<a else J.has_edge(u-a,v-a)
        elif u<d and v<2*d:val=v==d+u
        else:continue
        fix[x]=bool(val);s.add_clause([x if val else -x])
    cap=[7-sum(fix.get(E[i][j],False) for j in range(d)) for i in range(d)]
    for i in range(d):
        if cap[i]==1:
            for u in range(2*d,n):
                x=E[i][u];fix[x]=False;s.add_clause([-x])
    def clause(ls):
        c=[]
        for l in ls:
            f=fix.get(abs(l))
            if f is None:c.append(l)
            elif f==(l>0):return
        s.add_clause(c)
    def bound(ls,k):
        if k<0:s.add_clause([])
        elif k<len(ls):
            for c in CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses:s.add_clause(c)
    for u in range(n):
        xs=[x for x in E[u] if x]
        bound([x for x in xs if x not in fix],7-sum(fix.get(x,False) for x in xs))
    for u in range(2*d,n):clause([E[i][u] for i in range(d)])
    # Unary excess counters on each extra outsider. The fixed private
    # representatives cost no excess. All marks use the same edge variables.
    excess=[]
    for u in range(2*d,n):
        xs=[E[i][u] for i in range(d) if E[i][u] not in fix]
        if len(xs)>1:
            from pysat.card import ITotalizer
            with ITotalizer(lits=xs,ubound=len(xs),top_id=pool.top) as t:
                for c in t.cnf.clauses:s.add_clause(c)
                excess+=t.rhs[1:]
                pool.occupy(pool.top+1,t.top_id)
    bound(excess,8*d-2*a*b-24-2*(F.number_of_edges()+J.number_of_edges()))
    for u in range(2*d,n-1):
        prefix=[]
        for i in reversed(range(d)):
            x,y=E[i][u],E[i][u+1]
            clause(prefix+[-x,y])
            q=pool.id();clause([-q,x,y]);clause([-q,-x,-y]);prefix.append(q)
    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        f=fix.get(E[u][v])
        if f is False:continue
        T=yes if f else opt
        T[u]|=1<<v;T[v]|=1<<u
    IJ=list(combinations(range(6),2))
    def cut(p):
        clause([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in IJ])
    def seed(p,free,spare):
        if len(p)==6:
            if p[0]<p[-1]:cut(p)
            return
        u=p[-1]
        for v in bits(free&(yes[u]|(opt[u] if spare else 0))):
            seed(p+(v,),free&~(yes[u]|1<<v),spare and (yes[u]>>v&1))
    for u in range(n):seed((u,),ALL^(1<<u),1)
    marks={};neighbors={}
    def addpair(i,j):
        if (i,j) in marks:return
        guards=(i,j)
        miss=set(guards)
        for z in range(d):
            own=guards[z>=a]
            if z!=own and not fix[E[z][own]] and cap[z]<2:miss.add(z)
        allowed=[u for u in range(d,n) if not any(fix.get(E[z][u]) for z in miss)]
        M=marks[i,j]={u:pool.id() for u in allowed}
        for u in allowed:
            for z in miss:clause([-M[u],-E[z][u]])
        s.add_clause(list(M.values()));bound(list(M.values()),6)
        for u in allowed:
            N=neighbors[i,j,u]={}
            for v in allowed:
                if u==v:continue
                z=pool.id();N[v]=z;x=E[u][v]
                clause([-z,M[v]]);clause([-z,x]);clause([z,-M[v],-x])
            for v in N:clause([-M[u]]+[z for w,z in N.items() if w!=v])
        for z in range(d):
            if z in miss or fix[E[z][guards[z>=a]]]:continue
            cover=pool.id()
            for u in allowed:clause([cover,-M[u],-E[z][u]])
            for u,v in combinations(allowed,2):
                clause([-cover,-M[u],-M[v],-E[u][v],E[z][u],E[z][v]])
    pairs=list(product(range(a),range(a,d)))
    pairs.sort(key=lambda p:(-sum(cap[z]==1 and not fix.get(E[z][p[z>=a]],True)
                                 for z in range(d)),cap[p[0]]+cap[p[1]],p))
    addpair(*pairs[0])
    stat=Counter()
    def finish(out):
        s.delete();return out,dict(stat),len(marks)
    while time.monotonic()<end:
        s.conf_budget(500)
        ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();stat['models']+=1
        g=[sum(1<<v for v,x in enumerate(row) if x and model[x-1]>0) for row in E]
        bad=0
        def path(p,free):
            nonlocal bad
            if len(p)==6:
                if p[0]<p[-1]:cut(p);bad+=1
                return
            u=p[-1]
            for v in bits(free&g[u]):
                if bad>=180:return
                path(p+(v,),free&~g[u])
        for u in range(n):
            if bad>=180:break
            path((u,),ALL^(1<<u))
        stat['p6']+=bad
        sels={pair:[u for u,m in M.items() if model[m-1]>0] for pair,M in marks.items()}
        for (i,j),sel in sels.items():
            M=marks[i,j]
            for u in sel:
                K=[v for v in sel if g[u]>>v&1]
                if all(g[v]>>w&1 for v,w in combinations(K,2)):
                    clause([-M[u]]+[z for w,z in neighbors[i,j,u].items() if w not in K]
                           +[-E[v][w] for v,w in combinations(K,2)])
                    bad+=1
        first=pairs[0];root=sels[first][0];reach=1<<root;todo=reach
        while todo:
            z=todo&-todo;todo-=z;new=g[z.bit_length()-1]&O&~reach;reach|=new;todo|=new
        cross=[E[u][v] for u in bits(reach) for v in bits(O^reach)]
        for pair,sel in sels.items():
            for u in sel:
                if not(reach>>u&1):
                    clause([-marks[first][root],-marks[pair][u]]+cross);bad+=1
        # Chordality by repeated simplicial deletion. Nonempty residue
        # iff some induced hole survives. Use even on models with P6:
        # a chordal residue still gives a sound reason to require a mark.
        def chordal(m):
            while m:
                for u in bits(m):
                    K=m&g[u]
                    if all(not (K&~(g[v]|1<<v)) for v in bits(K)):break
                else:return False
                m^=1<<u
            return True
        missing=[p for p in pairs if p not in marks and chordal(reach&~(g[p[0]]|g[p[1]]))]
        if missing:
            addpair(*missing[0]);continue
        if bad:continue
        assert all(not chordal(reach&~(g[i]|g[j])) for i,j in pairs)
        for k in (1,2,3):
            win,T=game(g,k)
            if win:break
        print('COMPLETION',a,b,'adjacency',g,'U',list(bits(reach)),
              'cop number',k if win else '>3',flush=True)
        if not win:
            print('T lex sorted triples', [int(T[i,j,l]) for i in range(n)
                  for j in range(i,n) for l in range(j,n)])
        return finish('completion')
    return finish('timeout')

atlas=nx.graph_atlas_g()
def profiles(a,b):
    def options(k,o):
        return [f for f in atlas if len(f)==k and max(dict(f.degree()).values())+o+1<=7]
    return [(f,j) for f,j in product(options(a,b), options(b,a))
            if 2*(f.number_of_edges()+j.number_of_edges())<=8*(a+b)-2*a*b-24]
for a,b,allow in [(4,5,63),(3,5,75),(2,5,65),(2,3,47)]:
    end=time.monotonic()+allow
    fs=profiles(a,b);tot=Counter();status={};marks=Counter()
    for l,(f,j) in enumerate(fs):
        secs=max(.4,min(10,(end-time.monotonic())/(len(fs)-l)*1.35))
        if time.monotonic()>=end:break
        out,stat,m=test(f,j,secs)
        status[l]=out;tot.update(stat);marks[m]+=1
    print((a,b),'of',len(fs),Counter(status.values()),'unexcluded indices in atlas product order',
          [l for l in range(len(fs)) if status.get(l)!='UNSAT'],
          'number of marked pairs at termination',dict(marks),'totals',dict(tot),flush=True)
```
