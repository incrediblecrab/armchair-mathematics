```python
import itertools as I, time, threading
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def adj(G):
    return [sum(1<<j for j in G[i]) for i in range(len(G))]

def add(A,x):
    return [a | (((x>>i)&1)<<len(A)) for i,a in enumerate(A)]+[x]

def paths(A,k):
    def go(t,avail):
        if len(t)==k:
            if t[0]<t[-1]: yield t
            return
        i=t[-1]
        for j in bits(avail&A[i]):
            yield from go(t+(j,),avail&~(A[i]|1<<j))
    for i in range(len(A)):
        yield from go((i,),((1<<len(A))-1)^(1<<i))

def resistant(A,F,k):
    N=[a|1<<i for i,a in enumerate(A)]
    n=len(A)
    C=list(I.combinations_with_replacement(range(n),k))
    idx={c:i for i,c in enumerate(C)}
    moves=[{idx[tuple(sorted(t))] for t in I.product(*(bits(N[i]) for i in c))} for c in C]
    S=[F & ~sum(0 for _ in ()) for c in C]
    for j,c in enumerate(C):
        for i in c: S[j]&=~N[i]
    while all(S):
        cache={}
        D=[]
        for z in S:
            if z not in cache:
                x=z
                for i in bits(z): x|=A[i]
                cache[z]=x
            D.append(cache[z])
        T=[]
        for z,ms in zip(S,moves):
            for j in ms: z&=D[j]
            T.append(z)
        if T==S:return True
        S=T
    return False

class CNF:
    def __init__(self):
        self.n=1
        self.cs=[[1]]
    def var(self):
        self.n+=1;return self.n
    def clause(self,*ls):
        if 1 in ls:return
        s={x for x in ls if x!=-1}
        if any(-x in s for x in s):return
        self.cs.append(list(s))
    def and2(self,x,y):
        if -1 in (x,y) or x==-y:return -1
        if x==1 or x==y:return y
        if y==1:return x
        z=self.var()
        self.cs.extend([[-z,x],[-z,y],[z,-x,-y]])
        return z

def runseed(J,D,end):
    A=adj(J);m=len(A);w=m;h=m+D+1
    F=(1<<m)-1;T=list(range(m+1,h));R=range(h)
    U=sum(1<<i for i,a in enumerate(A) if a.bit_count()<D)
    B=A+[0]
    masks=[]
    for x in range(1,F+1):
        if x&~U or x.bit_count()>=D:continue
        P=add(B,x|1<<w)
        if next(paths(P,6),None) is None and resistant(P,F,1):masks.append(x)
    if not masks:return True,[],0,0
    f=CNF()
    E=[[(-1 if i!=j else 1) for j in R] for i in R]  # closed moves
    for j in R:
        for i in range(j):
            if j<m:e=1 if A[i]>>j&1 else -1
            elif j==m:e=-1
            elif i==w:e=1
            else:e=f.var()
            E[i][j]=E[j][i]=e
    P=[[f.var() for x in masks] for i in T]
    for q,i in enumerate(T):
        f.clause(*P[q])
        for x,z in zip(masks,P[q]):
            for j in range(m):f.clause(-z,E[i][j] if x>>j&1 else -E[i][j])
    for p,x in enumerate(masks):
        Z=add(B,x|1<<w)
        for q in range(p,len(masks)):
            y=masks[q]
            ok=[False,False]
            for e in (0,1):
                G=add(Z,y|1<<w|e<<(w+1))
                if (max(a.bit_count() for a in G)<=D and next(paths(G,6),None) is None
                    and resistant(G,F,1)):ok[e]=True
            for i,j in I.combinations(range(D),2):
                if not any(ok):f.clause(-P[i][p],-P[j][q])
                elif not all(ok):f.clause(-P[i][p],-P[j][q],E[T[i]][T[j]] if ok[1] else -E[T[i]][T[j]])
    for i,j in zip(T,T[1:]):
        prefix=1
        for t in list(reversed(range(m)))+[t for t in T if t not in (i,j)]:
            x,y=E[i][t],E[j][t]
            f.clause(-prefix,-x,y)
            z=f.var()
            f.clause(-prefix,x,y,z)
            f.clause(-prefix,-x,-y,z)
            prefix=z
    from pysat.card import CardEnc,EncType
    for i in R:
        es=[E[i][j] for j in R if i!=j]
        vs=[e for e in es if e>1];k=D-es.count(1)
        if k<0:return True,[],0,0
        if k<len(vs):
            cc=CardEnc.atmost(vs,bound=k,top_id=f.n,encoding=EncType.seqcounter)
            f.cs.extend(cc.clauses);f.n=max(f.n,cc.nv)
    for i in R:
        for j in R:
            if i==j:continue
            f.clause(*(f.and2(E[i][r],-E[j][r]) for r in R if r!=i and r!=j))
    # S: safe at the start of the cops' turn. Q: a safe robber reply exists.
    # L factors the universal joint move into two universal one-cop moves.
    S={};Q={};L={}
    for i,j in I.combinations_with_replacement(R,2):
        ss=[]
        for r in R:
            s=-1 if 1 in (E[i][r],E[j][r]) else f.var()
            S[i,j,r]=S[j,i,r]=s
            ss.append(s)
            if s!=-1:
                f.clause(-s,-E[i][r]);f.clause(-s,-E[j][r])
        f.clause(*ss)
        for r in R:
            q=f.var()
            Q[i,j,r]=Q[j,i,r]=q
            f.clause(-q,*(f.and2(E[r][v],S[i,j,v]) for v in R))
    for i,j,r in I.product(R,repeat=3):
        l=L[i,j,r]=f.var()
        for v in R:
            if E[j][v]!=-1:f.clause(-l,-E[j][v],Q[i,v,r])
    for i,j in I.combinations_with_replacement(R,2):
        for r in R:
            s=S[i,j,r]
            if s!=-1:
                for v in R:
                    if E[i][v]!=-1:f.clause(-s,-E[i][v],L[v,j,r])
    if time.monotonic()>=end:return False,[],0,0
    ans=[];hits=0;bad=0
    with Solver(name="cadical195",bootstrap_with=f.cs) as sol:
        # CaDiCaL's conflict budget avoids uninterruptible long calls.
        while time.monotonic()<end:
            sol.conf_budget(3000)
            z=sol.solve_limited()
            if z is None:continue
            if not z:return True,ans,hits,bad
            model=set(sol.get_model())
            A1=[sum(1<<j for j in R if i!=j and E[i][j] in model) for i in R]
            cuts=set()
            for t in paths(A1,6):
                cut=frozenset((-E[t[i]][t[j]] if j==i+1 else E[t[i]][t[j]])
                              for j in range(6) for i in range(j))
                assert 1 not in cut
                cuts.add(cut-{-1})
            if cuts:
                for cut in cuts:sol.add_clause(list(cut))
                bad+=1
                continue
            assert resistant(A1,(1<<h)-1,2)
            gg=nx.Graph()
            gg.add_nodes_from(R)
            gg.add_edges_from((i,j) for i in R for j in bits(A1[i]) if j<i)
            if not any(nx.is_isomorphic(gg,g) for g in ans):ans.append(gg)
            hits+=1
            sol.add_clause([(-e if e in model else e) for i in R for e in E[i][:i] if e>1])
    return False,ans,hits,bad

deadline=time.monotonic()+253
atlas=nx.graph_atlas_g()
for D in (8,7,6):
    m=13-D; Jlist=[]
    for j in atlas:
        if len(j)!=m or min(dict(j.degree()).values())==0 or max(dict(j.degree()).values())>D:continue
        a=adj(j)
        if next(paths(a,6),None) is None and resistant(a,(1<<m)-1,1):Jlist.append(j)
    print("h=14 actual D",D,"root-complement seeds",len(Jlist),flush=True)
    total=[];done=0
    for j in Jlist:
        if time.monotonic()>=deadline:break
        end=min(deadline,time.monotonic()+(35 if D==8 else 12))
        exhausted,graphs,hits,bad=runseed(j,D,end)
        done+=exhausted
        code=lambda g:nx.to_graph6_bytes(g,header=False).strip().decode()
        print("J",code(j),"exhausted",exhausted,"labeled hits",hits,
              "P6 cuts batches",bad,"cores",[code(g) for g in graphs],flush=True)
        for g in graphs:
            if not any(nx.is_isomorphic(g,h) for h in total):total.append(g)
    print("D",D,"exhausted seeds",done,"/",len(Jlist),"distinct so far",len(total),flush=True)
    if time.monotonic()>=deadline:break
```
