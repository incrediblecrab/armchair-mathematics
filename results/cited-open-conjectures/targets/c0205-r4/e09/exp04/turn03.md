```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

start=monotonic()
N=14
V=range(N)
ALL=(1<<N)-1
bc=np.array([i.bit_count() for i in range(ALL+1)],dtype=np.int16)
def key(T,P):
    def root(u,v):
        return ('p' if u in P else 'q')+'('+''.join(sorted(root(w,u) for w in T[u] if w!=v))+')'
    return min(root(u,None) for u in T)

types={}
for m in range(1,9):
    for T in ([nx.empty_graph(1)] if m==1 else nx.nonisomorphic_trees(m)):
        if m+sum(d==1 for _,d in T.degree)>10: continue
        c=nx.bipartite.color(T)
        for side in (0,1):
            P=sorted(u for u in T if c[u]==side)
            Q=sorted(set(T)-set(P))
            if max(len(P),len(Q))<=4:
                types[key(T,P)]=(len(P),len(Q),tuple((Q.index(t),P.index(v)) for t in Q for v in T[t]))
K=sorted(types)
def forests(p,q,h):
    def rec(j,a,b,c,L):
        if not c:
            if a==b==0: yield L
            return
        if not c<=a+b<=8*c or max(a,b)>4*c: return
        for i in range(j,len(K)):
            x,y,_=types[K[i]]
            if x<=a and y<=b: yield from rec(i,a-x,b-y,c-1,L+(i,))
    for L in rec(0,p,q,14-h,()):
        H=[]; a=0; b=p
        for i in L:
            x,y,E=types[K[i]]
            H.extend((b+u,a+v) for u,v in E); a+=x; b+=y
        yield L,tuple(sorted(H))

def bounds(p,l,H):
    I=[[] for _ in V]; adj=[set() for _ in V]
    for i,(u,v) in enumerate(H):
        I[u].append(i); I[v].append(i); adj[u].add(v); adj[v].add(u)
    def low(u,v,G):
        if len(adj[u])!=1: return 2
        if l>=5: return 3
        W=[w for w in G if w!=u and v not in adj[w] and len(adj[w])<=1]
        return 3 if any(adj[a]==adj[b] for a,b in combinations(W,2)) else 4
    lo=[low(u,v,range(p,14)) for u,v in H]
    hi=[12-low(v,u,range(p)) for u,v in H]
    while all(a<=b for a,b in zip(lo,hi)):
        old=(tuple(lo),tuple(hi)); caps=[]
        for u,J in enumerate(I):
            d=len(J); g=max(4,d)
            m=[lo[i] if u<p else 12-hi[i] for i in J]
            slack=13+d-g-sum(m)
            if slack<0: return
            caps.append(min((p if u<p else 14-p)-1+d,g+slack))
            for i,s in zip(J,m):
                if u<p: hi[i]=min(hi[i],s+slack)
                else: lo[i]=max(lo[i],12-s-slack)
        if sum(caps[:p])<3*p-l+len(H) or sum(caps[p:])<3*(14-p)-l+len(H): return
        if old==(tuple(lo),tuple(hi)): return lo,hi

@lru_cache(maxsize=2)
def table(p):
    X=[]; Y=[]
    for a,b in combinations(V,2):
        rem=ALL^(1<<a)^(1<<b); x=rem
        while x:
            if 2<=x.bit_count()<=10: X.append(x); Y.append(rem^x)
            x=(x-1)&rem
    X=np.array(X,np.uint16); Y=np.array(Y,np.uint16)
    P=(1<<p)-1; Q=ALL^P
    A=[(X&(1<<i))!=0 for i in V]; B=[(Y&(1<<i))!=0 for i in V]
    cr={(u,v):A[u]&B[v] for u in range(p,14) for v in range(p)}
    return X,Y,bc[X],bc[X&P],bc[Y&P],bc[X&Q],bc[Y&Q],A,B,cr

def local(p,l,H,bds):
    q=14-p
    X,Y,size,xp,yp,xq,yq,A,B,cr=table(p)
    deg=Counter(v for e in H for v in e)
    count=np.zeros(len(X),np.uint8)
    for e in H: count+=cr[e]
    good=count==1
    row=np.maximum(0,4-p+yp); col=np.maximum(0,4-q+xq)
    good&=(row*xp+col*yq<=l)&((xp==0)|(row<=l-2))&((yq==0)|(col<=l-2))
    for u in range(p,14): good &= ~A[u]|(q-yq-1+deg[u]>=4)
    for v in range(p): good &= ~B[v]|(p-xp-1+deg[v]>=4)
    return [(X[z],Y[z]) for i,e in enumerate(H)
            for z in [good&cr[e]&(size>=bds[0][i])&(size<=bds[1][i])]]

def upward(M):
    a=np.zeros(ALL+1,bool); a[M]=True
    for j in V:
        b=a.reshape(-1,2,1<<j); b[:,1,:]|=b[:,0,:]
    return a
def reduceD(p,l,H,D):
    I=[[i for i,e in enumerate(H) if u in e] for u in V]
    P=(1<<p)-1
    while all(len(x) for x,y in D):
        keep=[np.ones(len(x),bool) for x,y in D]; cache=[]; caps=[]
        for u,J in enumerate(I):
            g=int(u>=p); part=14-p if g else p; own=ALL^P if g else P
            Ms=[D[i][g] for i in J]
            vals=[(bc[M],bc[M&own],bc[M&(ALL^own)]) for M in Ms]
            mins=[tuple(int(z.min()) for z in v) for v in vals]
            tot=tuple(sum(a) for a in zip((0,0,0),*mins))
            caps.append(min(part-1+len(J)-tot[1],13+len(J)-tot[0]))
            cache.append((vals,mins,tot))
            if len(J)>1:
                up=[upward(M) for M in Ms]
                for a,i in enumerate(J):
                    for b in range(len(J)):
                        if a!=b: keep[i]&=up[b][ALL^Ms[a]]
        sums=(sum(caps[:p]),sum(caps[p:]))
        targets=(3*p-l+len(H),3*(14-p)-l+len(H))
        for u,J in enumerate(I):
            g=int(u>=p); d=len(J); part=14-p if g else p
            lower=max(4,d,targets[g]-sums[g]+caps[u])
            if lower>caps[u]: return
            budgets=(13+d-lower,part-1+d-lower,14-part)
            vals,mins,tot=cache[u]
            for a,i in enumerate(J):
                for j in range(3): keep[i]&=(vals[a][j]<=budgets[j]-tot[j]+mins[a][j])
        if all(np.all(k) for k in keep): return D
        D=[(x[k],y[k]) for (x,y),k in zip(D,keep)]

def encode(p,l,H,D):
    pool=IDPool(); C=[]
    def card(Z,lo,hi):
        Z=list(Z)
        for lits,k in ((Z,hi),([-z for z in Z],len(Z)-lo)):
            if k<0: C.append([])
            elif not k: C.extend([[-z] for z in lits])
            elif k<len(Z): C.extend(CardEnc.atmost(lits,k,vpool=pool).clauses)
    A={(u,v):pool.id() for u in V for v in V if u!=v and (u<p or v>=p or (u,v) in H)}
    C.extend([[A[e]] for e in H])
    for u in V:
        card([a for (v,w),a in A.items() if v==u],3 if u<p else 4,3 if u<p else 13)
        card([a for (v,w),a in A.items() if w==u],4 if u<p else 3,13 if u<p else 3)
    L={e:a for e,a in A.items() if e[0]<p<=e[1]}
    card(L.values(),l,l)
    for u in V: card([a for e,a in L.items() if u in e],0,l-2)
    for s,t in combinations(V,2): C.append([a for e,a in L.items() if s not in e and t not in e])
    XX=[]; YY=[]
    for i,(t,h) in enumerate(H):
        B=[pool.id() for _ in V]; F=[pool.id() for _ in V]; S=[pool.id() for _ in V]
        XX.append(B); YY.append(F)
        for a,b,c in zip(B,F,S): C.extend([[a,b,c],[-a,-b],[-a,-c],[-b,-c]])
        card(S,2,2); C.extend([[B[t]],[F[h]]])
        for (u,v),a in A.items():
            if (u,v)!=(t,h):
                C.append([-B[u],-F[v]] if (u,v) in H else [-B[u],-F[v],-a])
        for M,Z in zip(D[i],(B,F)):
            uniq=np.unique(M)
            card(Z,int(bc[uniq].min()),int(bc[uniq].max()))
            common=int(np.bitwise_and.reduce(uniq)); union=int(np.bitwise_or.reduce(uniq))
            for u,a in enumerate(Z):
                if common>>u&1: C.append([a])
                if not (union>>u&1): C.append([-a])
            if 1<len(uniq)<=100:
                sel=[]
                for x in map(int,uniq):
                    z=pool.id(); sel.append(z)
                    C.extend([[-z,a if x>>u&1 else -a] for u,a in enumerate(Z)])
                C.append(sel)
    for i,(t,h) in enumerate(H):
        for j,(u,v) in enumerate(H[:i]):
            if t==u: C.extend([[-a,-b] for a,b in zip(YY[i],YY[j])])
            if h==v: C.extend([[-a,-b] for a,b in zip(XX[i],XX[j])])
    return C,A

def solve(p,l,H,D):
    C,A=encode(p,l,H,D)
    with Solver(name='g4',bootstrap_with=C) as s:
        for iteration in range(100):
            s.conf_budget(18000)
            res=s.solve_limited()
            if res is not True: return 'UNSAT' if res is False else 'unknown'
            pos=set(s.get_model())
            E=sorted(e for e,a in A.items() if a in pos)
            G=nx.DiGraph(); G.add_nodes_from(V); G.add_edges_from(E)
            cuts=set(); checks=0; cert={}
            for m in range(3):
                for S in combinations(V,m):
                    T=G.subgraph(set(V)-set(S)).copy(); checks+=1
                    if not nx.is_strongly_connected(T):
                        X=next(X for X in nx.strongly_connected_components(T)
                               if all(v in X for u in X for v in T[u]))
                        Y=set(T)-X
                        cuts.add(tuple(a for (u,v),a in A.items() if u in X and v in Y))
                    elif m==2:
                        for e in H:
                            u,v=e
                            if e in cert or u in S or v in S: continue
                            T.remove_edge(*e); X={u}|nx.descendants(T,u); Y=set(T)-X
                            if v in Y:
                                assert [f for f in E if f[0] in X and f[1] in Y]==[e]
                                cert[e]=(sorted(X),S,sorted(Y))
                            T.add_edge(*e)
            if not cuts:
                assert checks==106 and len(cert)==len(H)
                assert all(G.out_degree(i)==3 and G.in_degree(i)>=4 if i<p else
                           G.in_degree(i)==3 and G.out_degree(i)>=4 for i in V)
                print("CANDIDATE",p,l,E,checks,cert,flush=True)
                return 'SAT'
            for cut in cuts: s.add_clause(cut)
        return 'unknown'

profiles=[(p,14-p,l,h) for p in (7,6) for l in range(3,13-(14-p)) for h in range(14-p+l,13)]
def run():
    for prof in profiles:
        p,q,l,h=prof; count=Counter(); pmcount=Counter(); cases=[]
        for idx,(L,H) in enumerate(forests(p,q,h)):
            perfect=False
            if prof==(7,7,3,10):
                G=nx.Graph(); G.add_edges_from(H)
                perfect=len(nx.max_weight_matching(G,maxcardinality=True))==7
            cases.append((not perfect,idx,L,H))
        for notpm,idx,L,H in sorted(cases):
            b=bounds(p,l,H)
            if b is None: ans='size packing'
            else:
                D=local(p,l,H,b)
                if any(not len(x) for x,y in D): ans='empty local'
                else:
                    D=reduceD(p,l,H,D)
                    if D is None: ans='cut packing'
                    else:
                        ans=solve(p,l,H,D)
                        if ans=='unknown': print("UNKNOWN",prof,idx,L,flush=True)
            count[ans]+=1
            if not notpm:
                pmcount[ans]+=1
                print("PM core after component bound",idx,ans,flush=True)
            if ans=='SAT': return
            if monotonic()-start>265:
                print("PARTIAL",prof,"through",idx,dict(count),"PM",dict(pmcount),flush=True); return
        print("COMPLETE",prof,dict(count),"PM subset",dict(pmcount),"sec",round(monotonic()-start,1),flush=True)
run()
```
