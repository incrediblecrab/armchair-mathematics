```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

# Finish the single unexhausted kernel case from turn 18. Here H has
# 13 vertices and maximum degree six. Pin a maximum-degree vertex p
# and the ENTIRE six-vertex graph R=H-N[p], using the graph atlas.
# A hole of order five or six in R was covered by the exhausted cases.
start=monotonic()
N=13
P=6
R=range(6)
L=range(7,13)
V=range(N)
FULL=(1<<N)-1

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def components(A,m):
    while m:
        seen=f=m&-m
        while f:
            q=0
            for v in bits(f):
                q|=A[v]
            f=q&m&~seen
            seen|=f
        yield seen
        m^=seen

def dismantles(A,m):
    while m.bit_count()>1:
        for u in bits(m):
            if any(not (m&A[u]&~A[v]) for v in bits(m&A[u]&~(1<<u))):
                m^=1<<u
                break
        else:
            return False
    return True

def holes(A,h):
    for vs in C(range(len(A)),h):
        m=sum(1<<v for v in vs)
        if all((A[v]&m).bit_count()==3 for v in vs) and next(components(A,m))==m:
            yield m

def paths(A):
    def dfs(p,m):
        u=p[-1]
        if len(p)==6:
            if p[0]<u:
                yield p
        else:
            for v in bits(m&A[u]):
                yield from dfs(p+(v,),m&~A[u]&~(1<<v))
    for u in range(len(A)):
        yield from dfs((u,),((1<<len(A))-1)^(1<<u))

def attach(A,t):
    n=len(A)
    return [a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]

class Game:
    def __init__(self,A,k,domain,exits=()):
        n=len(A)
        self.k=k
        self.ns=[list(bits(m)) for m in A]
        self.S=np.full((n,)*k,domain,dtype=np.uint32)
        d=np.array([domain&~a for a in A],dtype=np.uint32)
        for ax in range(k):
            shape=[1]*k
            shape[ax]=n
            self.S&=d.reshape(shape)
        self.ex=np.zeros_like(self.S)
        for t,watchers in exits:
            blind=np.ones((n,)*k,dtype=bool)
            for ax in range(k):
                shape=[1]*k
                shape[ax]=n
                blind&=np.array([not(watchers>>i&1) for i in range(n)]).reshape(shape)
            self.ex[blind]|=t
        self.tabs=[]
        for off in range(0,n,8):
            tab=[0]*256
            for m in range(1,256):
                j=(m&-m).bit_length()-1+off
                tab[m]=tab[m&(m-1)]|(A[j] if j<n else 0)
            self.tabs.append(np.array(tab,dtype=np.uint32))
    def dil(self,s):
        d=self.ex.copy()
        for i,t in enumerate(self.tabs):
            d|=t[(s>>(8*i))&255]
        return d
    def step(self,s):
        z=self.dil(s)
        for ax in range(self.k):
            a=np.moveaxis(z,ax,0)
            z=np.moveaxis(np.stack([np.bitwise_and.reduce(a[l],axis=0) for l in self.ns]),0,ax)
        return self.S&z
    def win(self,start=None):
        s=self.S
        rounds=1
        while True:
            if np.any((s if start is None else s[start])==0):
                return rounds
            t=self.step(s)
            if np.array_equal(s,t):
                return None
            s=t
            rounds+=1

def templates(A,k):
    fixed=len(A)
    m=fixed+k
    pairs=list(C(range(6),2))
    ans=set()
    for p in permutations(range(m),6):
        if p[0]>p[-1] or any(x not in p for x in range(fixed,m)):
            continue
        terms=[]
        for i,j in pairs:
            u,v=sorted((p[i],p[j]))
            edge=j==i+1
            if v<fixed or u==P:
                actual=bool(A[u]>>v&1) if v<fixed else True
                if edge!=actual:
                    break
            else:
                terms.append((u,v,-1 if edge else 1))
        else:
            ans.add(tuple(sorted(terms)))
    return ans

class Case:
    def __init__(self,B,domain,F):
        self.domain=domain
        self.top=1
        self.s=Minisat22(bootstrap_with=[[1]])
        self.conjs={}
        self.starts={}
        self.stats=Counter()
        self.E=E=[[1]*N for _ in V]
        for u,v in C(V,2):
            if v<P:
                e=1 if B[u]>>v&1 else -1
            elif v==P or u==P:
                e=1 if v in L else -1
            else:
                e=self.new()
            E[u][v]=E[v][u]=e

        edges=list(C(V,2))
        def lex(perm):
            pre=1
            for u,v in edges:
                a,b=E[u][v],E[perm[u]][perm[v]]
                if a==b:
                    continue
                self.cl([-pre,a,-b])
                z=self.new()
                self.cl([-pre,-a,-b,z])
                self.cl([-pre,a,b,z])
                pre=z
        for u in range(7,12):
            p=list(V)
            p[u],p[u+1]=p[u+1],p[u]
            lex(p)
        for iso in nx.isomorphism.GraphMatcher(F,F).isomorphisms_iter():
            lex([iso[i] if i<P else i for i in V])

        for u in V:
            ls=[E[u][v] for v in V if u!=v]
            bound=6-ls.count(1)
            ls=[l for l in ls if abs(l)!=1]
            if bound<len(ls):
                enc=CardEnc.atmost(lits=ls,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.s.append_formula(enc.clauses)
        for u,v in permutations(V,2):
            self.cl([self.AND([E[u][w],-E[v][w]]) for w in V if w not in (u,v)])
        for k in (1,2):
            pats=templates(B+[1<<P],k)
            for xs in C(L,k):
                vs=tuple(range(7))+xs
                for pat in pats:
                    self.cl([sg*E[vs[u]][vs[v]] for u,v,sg in pat])

        # With p stationary, extra edges from a helper into R can only
        # help the mobile cop. Forbid each minimal winning helper type.
        minimal=[]
        for t in sorted(range(64),key=int.bit_count):
            if any(t&u==u for u in minimal):
                continue
            A=attach(attach(B,0),t|(1<<P))
            if Game(A,1,domain).win() is not None:
                minimal.append(t)
                for x in L:
                    self.cl([-E[x][u] for u in bits(t)])
        for X in C(V,2):
            self.register(X)

    def new(self):
        self.top+=1
        return self.top
    def cl(self,lits):
        q=set(lits)
        if 1 in q or any(-l in q for l in q):
            return
        q.discard(-1)
        self.s.add_clause(sorted(q,key=abs))
    def AND(self,lits):
        q=set(lits)
        if -1 in q or any(-l in q for l in q):
            return -1
        q.discard(1)
        if len(q)<2:
            return next(iter(q),1)
        key=tuple(sorted(q))
        if key not in self.conjs:
            z=self.conjs[key]=self.new()
            for l in q:
                self.cl([-z,l])
        return self.conjs[key]
    def register(self,X):
        if X not in self.starts:
            ls=self.starts[X]=[]
            for r in V:
                a=self.AND([-self.E[x][r] for x in X])
                z=self.new() if a!=-1 else -1
                self.cl([-z,a])
                ls.append(z)
            self.cl(ls)

    def run(self,pool,end):
        E=self.E
        while monotonic()<end:
            self.s.conf_budget(800)
            ok=self.s.solve_limited()
            if ok is None:
                continue
            if not ok:
                return True
            M=self.s.get_model()
            A=[sum(1<<v for v,e in enumerate(row) if (M[abs(e)-1]>0)==(e>0)) for row in E]
            self.stats['models']+=1
            cc=list(components(A,FULL))
            if len(cc)>1:
                for m in cc:
                    self.cl([E[u][v] for u in bits(m) for v in bits(FULL^m)])
                continue
            ps=list(islice(paths(A),96))
            if ps:
                for p in ps:
                    self.cl([E[p[i]][p[j]]*(-1 if j==i+1 else 1) for i,j in C(range(6),2)])
                continue
            self.stats['connected P6-free']+=1
            if Game(A,1,self.domain).win() is not None:
                # The robber cannot use any of the unfixed edges, so
                # all current mobile-cop moves suffice in every supergraph
                # with the same pinned R and the same stationary guard.
                self.cl([-E[u][v] for u,v in C(V,2) if v in L and A[u]>>v&1])
                self.stats['stationary p']+=1
                continue
            guard=False
            for u in V:
                rem=FULL^A[u]
                if all(dismantles(A,m) for m in components(A,rem)):
                    self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for v in V if v!=u]+
                            [E[v][w]*(-1 if A[v]>>w&1 else 1) for v,w in C(bits(rem),2)])
                    guard=True
            if guard:
                self.stats['other stationary guard']+=1
                continue

            g=Game(A,2,FULL)
            after=g.step(g.S)
            win=sorted((X for X in CR(V,2) if not after[X]),key=lambda X:int(g.S[X]).bit_count())
            if win:
                trap=FULL^g.dil(g.S)
                for X in win[:6]:
                    self.register(X)
                    pending=int(g.S[X])
                    if pending:
                        for Y in product(*(g.ns[x] for x in X)):
                            lose=pending&int(trap[Y])
                            for r in bits(lose):
                                self.cl([-self.starts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]+
                                        [self.AND([E[r][v]]+[-E[y][v] for y in Y]) for v in V])
                            pending&=~lose
                            if not pending:
                                break
                    assert not pending
                self.stats['two-turn']+=1
                continue
            if g.win() is None:
                assert all(A[u]&~(1<<u)&~A[v] for u,v in permutations(V,2))
                F=nx.Graph()
                F.add_nodes_from(V)
                F.add_edges_from((u,v) for u,v in C(V,2) if A[u]>>v&1)
                ds=tuple(sorted(a.bit_count() for a in A))
                if not any(nx.is_isomorphic(F,G) for G,B in pool[ds]):
                    pool[ds].append((F,A))
                self.stats['two-cop evasion']+=1
            else:
                self.stats['eventual capture']+=1
            self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in C(V,2)])
        return False

def certify(A):
    # Return to the ambient 21-vertex three-cop game. A is the connected
    # remainder outside the degree-seven guard g. Every actual portal is
    # a neighbor of g, and its nonempty A-type has size at most six.
    sat=sum(1<<v for v in V if A[v].bit_count()==8)
    hist=Counter()
    left=[]
    for t in range(1,1<<N):
        if t&sat or t.bit_count()>6:
            continue
        B=attach(attach(A,0),t|(1<<N))
        if next(paths(B),None) is not None:
            continue
        if all(dismantles(A,m) for m in components(A,FULL^t)):
            hist['stationary portal']+=1
        elif Game(B,2,FULL).win() is not None:
            hist['two mobile guarded']+=1
        else:
            left.append(t)
    nr=len(left)
    while left:
        exits=[(t,t|(1<<N)) for t in left]
        remain=[]
        for t in left:
            B=attach(attach(A,0),t|(1<<N))
            k=Game(B,3,FULL,exits).win(start=N)
            if k is None:
                remain.append(t)
            else:
                hist['release in '+str(k)]+=1
        if remain==left:
            break
        left=remain
    return nr,dict(hist),left

atlas=nx.graph_atlas_g()
layout=[]
skips=Counter()
for i,F in enumerate(atlas):
    if len(F)!=6:
        continue
    B=[(1<<u)|sum(1<<v for v in F[u]) for u in R]
    cc=[m for m in components(B,63) if not dismantles(B,m)]
    if not cc or next(paths(B),None) is not None:
        skips['easy residual or P6']+=1
    elif any(holes(B,5)) or any(holes(B,6)):
        skips['already covered longer hole']+=1
    else:
        assert len(cc)==1 and any(holes(B,4))
        layout.append((i,B,cc[0],F))
print('six-vertex residuals:',len(layout),'layouts to exhaust;',dict(skips),flush=True)

pool=defaultdict(list)
totals=Counter()
unfinished=[]
for i,B,domain,F in layout:
    q=Case(B,domain,F)
    try:
        ok=q.run(pool,min(start+246,monotonic()+12))
        if not ok:
            unfinished.append((i,q))
        print('atlas',i,'exhausted',ok,'kernel evasion models',q.stats['two-cop evasion'],
              'elapsed',round(monotonic()-start,1),flush=True)
    finally:
        if not unfinished or unfinished[-1][1] is not q:
            totals.update(q.stats)
            q.s.delete()
# Retain incremental clauses for any difficult layouts.
final=[]
for j,(i,q) in enumerate(unfinished):
    try:
        share=max(0,(start+255-monotonic())/(len(unfinished)-j))
        if not q.run(pool,monotonic()+share):
            final.append(i)
    finally:
        totals.update(q.stats)
        q.s.delete()
print('missing-case residual layouts',len(layout),'unfinished',final,'stats',dict(totals),flush=True)
allkernels=[p for bucket in pool.values() for p in bucket]
print('distinct kernels in missing-case layouts',len(allkernels),flush=True)
for F,A in allkernels:
    nr,counts,left=certify(A)
    print('graph6',nx.to_graph6_bytes(F,header=False).strip().decode(),
          'resistant before release',nr,'entrance outcomes',counts,
          'unresolved nonempty portal types',left,flush=True)
print('elapsed',round(monotonic()-start,1),flush=True)
```
