```python
from itertools import combinations, product
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# Replay by whole shore size, leaving every intra-shore edge variable.
# No minimum-order, radius, or previously reported UNSAT filter is used.
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m -= z

def game(g,k):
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
            unknown.append((u,v,x))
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
            for c in CardEnc.atmost(xs,k,vpool=pool,encoding=EncType.seqcounter).clauses:
                s.add_clause(c)
    for u in range(n):
        xs=[E[u][v] for v in range(n) if u!=v]
        bound([x for x in xs if x not in fixed],7-sum(fixed.get(x,False) for x in xs))
    for w in range(2*d,n):cl([E[i][w] for i in range(d)])
    duplicate=[]
    for x in intra:
        y=pool.id();cl([-x,y]);cl([x,-y]);duplicate.append(y)
    bound(intra+duplicate+[E[i][w] for i in range(d) for w in range(2*d,n)
                           if E[i][w] not in fixed], 6*d-2*a*b)
    def lex(X,Y):
        prefix=[]
        for x,y in zip(X,Y):
            if x==y:continue
            cl(prefix+[-x,y])
            z=pool.id();cl([-z,x,y]);cl([-z,-x,-y]);prefix.append(z)
    # Choose a lex-min labeling of the shore adjacency matrix first.
    # For a transposition i<j, the first difference is read against the
    # first w != i,j whose two adjacency entries differ.
    for shore in (A,B):
        for i,j in combinations(shore,2):
            W=[w for w in shore if w not in (i,j)]
            lex([E[i][w] for w in W],[E[j][w] for w in W])
    for u in range(2*d,n-1):
        lex([E[i][u] for i in reversed(range(d))],[E[i][u+1] for i in reversed(range(d))])

    IJ=list(combinations(range(6),2))
    def cut(P):
        cl([(-1 if j==i+1 else 1)*E[P[i]][P[j]] for i,j in IJ])
    yes=[0]*n;opt=[0]*n
    for u,v in combinations(range(n),2):
        q=fixed.get(E[u][v])
        if q is False:continue
        M=yes if q else opt
        M[u]|=1<<v;M[v]|=1<<u
    def seed(P,free,k):
        if len(P)==6:
            if P[0]<P[-1]:cut(P)
            return
        u=P[-1]
        for v in bits(free&(yes[u]|(opt[u] if k else 0))):
            seed(P+(v,),free&~(yes[u]|1<<v),k-(not(yes[u]>>v&1)))
    for u in range(n):seed((u,),FULL^(1<<u),2)

    pairs=list(product(A,B));U={u:pool.id() for u in O};marks={};park={}
    def hole(p):
        M=marks[p]={u:pool.id() for u in O if all(fixed.get(E[i][u]) is not True for i in p)}
        cl(list(M.values()));bound(list(M.values()),6)
        for u,m in M.items():
            cl([-m,U[u]])
            for i in p:cl([-m,-E[i][u]])
            L=[wit([vmark,E[u][v]]) for v,vmark in M.items() if u!=v]
            for j in range(len(L)):cl([-m]+L[:j]+L[j+1:])
        for i in range(d):
            if i in p:continue
            link=E[i][p[int(i>=a)]]
            cover=pool.id()
            for u,m in M.items():cl([link,cover,-m,-E[i][u]])
            for u,v in combinations(M,2):
                cl([-cover,-M[u],-M[v],-E[u][v],E[i][u],E[i][v]])
    hole(pairs[0])
    safe={p:{u:wit([-E[i][u] for i in p]) for u in O} for p in pairs}
    def addpark(t):
        Q=park[t]={u:pool.id() for u in O}
        cl(list(Q.values()))
        for u in O:
            cl([-Q[u],U[u]]);cl([-Q[u],-E[t][u]])
        for p in pairs:
            W={u:wit([Q[u],safe[p][u]]) for u in O}
            for r in O:cl([-Q[r]]+[wit([E[r][u],W[u]]) for u in O])
    S=[{u:pool.id() for u in O} for _ in (0,1)]
    placements=[[(x,y,z) for x,y in combinations(A,2) for z in B],
                [(x,y,z) for x in A for y,z in combinations(B,2)]]
    for k in (0,1):
        cl(list(S[k].values()))
        for u in O:cl([-S[k][u],U[u]])
        for C in placements[k]:
            W={u:wit([S[1-k][u]]+[-E[i][u] for i in C]) for u in O}
            for r in O:cl([-S[k][r]]+[wit([E[r][u],W[u]]) for u in O])
    stat=Counter()
    def finish(out):
        s.delete()
        return out,dict(stat),len(marks),len(park),round(time.monotonic()-start,2)
    while time.monotonic()-start<limit:
        s.conf_budget(500);ans=s.solve_limited()
        if ans is None:continue
        if not ans:return finish('UNSAT')
        model=s.get_model();stat['models']+=1;cnt=0
        g=[sum(1<<v for v in range(n) if v!=u and model[E[u][v]-1]>0) for u in range(n)]
        def path(P,free):
            nonlocal cnt
            if len(P)==6:
                if P[0]<P[-1]:cut(P);cnt+=1
                return
            u=P[-1]
            for v in bits(free&g[u]):
                if cnt>=320:return
                path(P+(v,),free&~g[u])
        for u in range(n):
            if cnt>=320:break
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
                    if all(not(K&~(g[v]|1<<v)) for v in bits(K)):break
                else:return False
                m^=1<<u
            return True
        missing=next((p for p in pairs if p not in marks and chordal(reach&~(g[p[0]]|g[p[1]]))),None)
        if missing is not None:hole(missing);cnt+=1
        if len(park)<3 or not cnt:
            nb=[m|1<<u for u,m in enumerate(g)]
            for t in sorted(range(n),key=lambda u:-(g[u]&reach).bit_count()):
                if t in park:continue
                R=reach&~nb[t]
                while R:
                    V=R
                    for i,j in pairs:
                        N=0
                        for u in bits(R&~(g[i]|g[j])):N|=nb[u]
                        V&=N
                    if V==R:break
                    R=V
                if not R:addpark(t);cnt+=1;break
        if cnt:continue
        for k in (1,2,3):
            win,T=game(g,k)
            if win:break
        print('completion',a,b,'adjacency',g,'U',reach,'cop number',k if win else 4,flush=True)
        if not win:
            print('T lex triples',[int(T[i,j,l]) for i in range(n) for j in range(i,n) for l in range(j,n)])
            return finish('counterexample')
        stat['game exclusions']+=1
        cl([-x if model[x-1]>0 else x for u,v,x in unknown])
    return finish('timeout')

cells=[(2,2),(2,3),(3,3),(2,4),(3,4),(4,4),(2,5),(3,5),(4,5),
       (2,6),(3,6),(4,6),(5,5),(5,6),(6,6)]
stop=time.monotonic()+275
for j,(a,b) in enumerate(cells):
    left=stop-time.monotonic()
    if left<=0:break
    print((a,b),scan(a,b,min(24,left/(len(cells)-j)*1.22)),flush=True)
```
