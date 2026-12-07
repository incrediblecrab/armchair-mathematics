```python
from itertools import combinations, product
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def unrestricted(g,k):
    n=len(g); N=[x|1<<u for u,x in enumerate(g)]
    tab=np.zeros((3,256),dtype=np.uint32)
    for j,row in enumerate(tab):
        for m in range(1,256):
            row[m]=row[m&(m-1)]|N[8*j+(m&-m).bit_length()-1]
    T=np.full((n,)*k,(1<<n)-1,dtype=np.uint32)
    for i in range(k):
        sh=[1]*k;sh[i]=n
        T&=~np.array(N,dtype=np.uint32).reshape(sh)
    while T.min():
        V=tab[0][T&255]|tab[1][(T>>8)&255]|tab[2][T>>16]
        for dim in range(k):
            V=np.moveaxis(V,dim,0)
            V=np.moveaxis(np.stack([np.bitwise_and.reduce(V[list(bits(m))],axis=0)
                                    for m in N]),0,dim)
        T1=T&V
        if np.array_equal(T,T1):break
        T=T1
    return not T.min(),T

def scan(a,b,limit):
    start=time.monotonic();n=24;d=a+b
    A=range(a);B=range(a,d);O=range(d,n)
    FULL=(1<<n)-1;OUT=FULL^((1<<d)-1)
    pool=IDPool();s=Solver(name="cadical195")
    true=pool.id();s.add_clause([true]);fixed={true:True}
    E=[[true]*n for _ in range(n)];unknown=[];intra=[]
    for u,v in combinations(range(n),2):
        x=pool.id();E[u][v]=E[v][u]=x
        if u<a<=v<d:q=True
        elif u<d<=v<2*d:q=v==d+u
        elif v<d and ((u<a and b==6) or (u>=a and a==6)):q=False
        elif v>=2*d and ((u<a and b==6) or (a<=u<d and a==6)):q=False
        else:
            unknown.append(x)
            if v<d:intra.append(x)
            continue
        fixed[x]=q;s.add_clause([x if q else -x])
    def cl(ls):
        c=[]
        for l in ls:
            q=fixed.get(abs(l))
            if q is None:c.append(l)
            elif q==(l>0):return
        s.add_clause(c)
    def wit(ls):
        t=[]
        for l in ls:
            q=fixed.get(abs(l))
            if q is None:t.append(l)
            elif q!=(l>0):return -true
        if len(t)<2:return t[0] if t else true
        z=pool.id()
        for l in t:cl([-z,l])
        return z
    def bound(xs,k):
        if k<0:s.add_clause([])
        elif len(xs)>k:
            for c in CardEnc.atmost(xs,k,vpool=pool).clauses:s.add_clause(c)
    for u in range(n):
        xs=[E[u][v] for v in range(n) if u!=v]
        bound([x for x in xs if x not in fixed],7-sum(fixed.get(x,False) for x in xs))
    for w in range(2*d,n):cl([E[i][w] for i in range(d)])
    double=[]
    for x in intra:
        y=pool.id();cl([-x,y]);cl([x,-y]);double.append(y)
    bound(intra+double+[E[i][w] for i in range(d) for w in range(2*d,n)
                        if E[i][w] not in fixed],6*d-2*a*b)
    def lex(X,Y):
        pref=[]
        for x,y in zip(X,Y):
            if x==y:continue
            cl(pref+[-x,y])
            z=pool.id();cl([-z,x,y]);cl([-z,-x,-y]);pref.append(z)
    for shore in (A,B):
        for i,j in combinations(shore,2):
            W=[w for w in shore if w not in (i,j)]
            lex([E[i][w] for w in W],[E[j][w] for w in W])
    for u in range(2*d,n-1):
        lex([E[i][u] for i in reversed(range(d))],[E[i][u+1] for i in reversed(range(d))])
    ij=list(combinations(range(6),2))
    def cut(P):cl([(-1 if j==i+1 else 1)*E[P[i]][P[j]] for i,j in ij])
    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        q=fixed.get(E[u][v])
        if q is False:continue
        row=yes if q else opt
        row[u]|=1<<v;row[v]|=1<<u
    def seed(P,free,k):
        if len(P)==6:
            if P[0]<P[-1]:cut(P)
            return
        u=P[-1]
        for v in bits(free&(yes[u]|(opt[u] if k else 0))):
            seed(P+(v,),free&~(yes[u]|1<<v),k-(not(yes[u]>>v&1)))
    for u in range(n):seed((u,),FULL^(1<<u),2)
    pairs=list(product(A,B));U={u:pool.id() for u in O};M={}
    def hole(p):
        J=M[p]={u:pool.id() for u in O if all(fixed.get(E[i][u]) is not True for i in p)}
        cl(list(J.values()));bound(list(J.values()),6)
        for u,m in J.items():
            cl([-m,U[u]])
            for i in p:cl([-m,-E[i][u]])
            L=[wit([vmark,E[u][v]]) for v,vmark in J.items() if u!=v]
            for j in range(len(L)):cl([-m]+L[:j]+L[j+1:])
        for i in range(d):
            if i in p:continue
            link=E[i][p[int(i>=a)]];cover=pool.id()
            for u,m in J.items():cl([link,cover,-m,-E[i][u]])
            for u,v in combinations(J,2):cl([-cover,-J[u],-J[v],-E[u][v],E[i][u],E[i][v]])
    hole(pairs[0])

    # Q[t,r] unites winning states over the OLD guard pair. The NEW
    # pair can be chosen arbitrarily. Need[t',r] is forced whenever
    # Q[t,r] and t->t'. No optional cop move is presumed to be legal.
    Q=[{r:pool.id() for r in O} for t in range(n)]
    need=[{r:pool.id() for r in O} for t in range(n)]
    for t in range(n):
        cl(list(Q[t].values()))
        for r in O:
            cl([-Q[t][r],U[r]]);cl([-Q[t][r],-E[t][r]])
            for z in range(n):cl([-Q[t][r],-E[t][z],need[z][r]])
    safe={p:{u:wit([-E[i][u] for i in p]) for u in O} for p in pairs}
    used=set()
    def rule(t,p):
        used.add((t,p))
        W={u:wit([Q[t][u],safe[p][u]]) for u in O}
        for r in O:cl([-need[t][r]]+[wit([E[r][u],W[u]]) for u in O])
    # Start with just the two extremes; separate the rest against models.
    for t in (0,d-1):
        for p in pairs:rule(t,p)
    stat=Counter()
    def finish(out):
        s.delete();return out,dict(stat),len(M),len(used),round(time.monotonic()-start,2)
    while time.monotonic()-start<limit:
        s.conf_budget(500);ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();stat['models']+=1;cnt=0
        g=[sum(1<<v for v in range(n) if v!=u and model[E[u][v]-1]>0) for u in range(n)]
        N=[x|1<<u for u,x in enumerate(g)]
        def path(P,free):
            nonlocal cnt
            if len(P)==6:
                if P[0]<P[-1]:cut(P);cnt+=1
                return
            u=P[-1]
            for v in bits(free&g[u]):
                if cnt>=240:return
                path(P+(v,),free&~g[u])
        for u in range(n):
            if cnt>=240:break
            path((u,),FULL^(1<<u))
        stat['p6']+=cnt
        sels={p:[u for u,m in J.items() if model[m-1]>0] for p,J in M.items()}
        for p,I in sels.items():
            J=M[p]
            for u in I:
                K=[v for v in I if g[u]>>v&1]
                assert len(K)>=2
                for L in combinations(K,3):
                    cl([-J[u]]+[-J[w] for w in L]+[-E[u][w] for w in L]);cnt+=1
                for v,w in combinations(K,2):
                    if u<v<w and g[v]>>w&1:
                        cl([-J[u],-J[v],-J[w],-E[u][v],-E[v][w],-E[u][w]]);cnt+=1
        r=sels[pairs[0]][0];reach=todo=1<<r
        while todo:
            z=todo&-todo;todo-=z;new=g[z.bit_length()-1]&OUT&~reach;reach|=new;todo|=new
        cross=[E[u][v] for u in bits(reach) for v in bits(OUT^reach)]
        for u in bits(OUT^reach):
            if model[U[u]-1]>0:cl([-U[r],-U[u]]+cross);cnt+=1
        def chordal(m):
            while m:
                for u in bits(m):
                    K=m&g[u]
                    if all(not(K&~N[v]) for v in bits(K)):break
                else:return False
                m^=1<<u
            return True
        missing=next((p for p in pairs if p not in M and chordal(reach&~(g[p[0]]|g[p[1]]))),None)
        if missing is not None:hole(missing);cnt+=1
        state=[sum(1<<r for r in O if model[Q[t][r]-1]>0) for t in range(n)]
        violations=[]
        for t in range(n):
            origins=0
            for z in bits(N[t]):origins|=state[z]
            for p in pairs:
                if (t,p) in used:continue
                pred=0
                for u in bits(state[t]&~(g[p[0]]|g[p[1]])):pred|=N[u]
                m=(origins&~pred).bit_count()
                if m:violations.append((m,t,p))
        for _,t,p in sorted(violations,reverse=True)[:5]:rule(t,p);cnt+=1
        if cnt:continue
        assert all(not chordal(reach&~(g[i]|g[j])) for i,j in pairs)
        for k in (1,2,3):
            win,T=unrestricted(g,k)
            if win:break
        stat['cop '+str(k) if win else 'evasion']+=1
        if not win:
            print('COUNTEREXAMPLE',a,b,g,'U',reach,'T lex triples',
                  [int(T[i,j,l]) for i in range(n) for j in range(i,n) for l in range(j,n)],flush=True)
            return finish('counterexample')
        cl([-x if model[x-1]>0 else x for x in unknown])
    return finish('timeout')

cells=[(2,3),(3,3),(2,4),(3,4),(2,5),(3,5),(4,5),(2,6),(3,6)]
stop=time.monotonic()+272
for j,(a,b) in enumerate(cells):
    left=stop-time.monotonic()
    if left<=0:break
    print((a,b),scan(a,b,min(38,left/(len(cells)-j)*1.1)),flush=True)
```
