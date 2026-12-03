```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# At order 21, a degree-seven guard g must leave one connected component
# H on all 13 nonneighbors. Enumerate the H requiring three cops, up
# to degree seven, by classifying fold-free kernels and reversing folds.
# Then test whether any such H can actually keep the third cop on g.
start=monotonic()
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def comps(A,m):
    while m:
        f=seen=m&-m
        while f:
            a=0
            for v in bits(f):
                a|=A[v]
            f=a&m&~seen
            seen|=f
        yield seen
        m^=seen

def paths(A):
    def dfs(p,m):
        v=p[-1]
        if len(p)==6:
            if p[0]<v:
                yield p
        else:
            for w in bits(A[v]&m):
                yield from dfs(p+(w,),m&~A[v]&~(1<<w))
    for v in range(len(A)):
        yield from dfs((v,),((1<<len(A))-1)^(1<<v))

def folds(A):
    return [(u,v) for u,v in permutations(range(len(A)),2) if not(A[u]&~(1<<u)&~A[v])]

def attach(A,t):
    n=len(A)
    return [a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]

def one(A,m):
    while m.bit_count()>1:
        for u in bits(m):
            if any(not(A[u]&m&~A[v]) for v in bits(m&A[u]&~(1<<u))):
                m^=1<<u
                break
        else:
            return False
    return True

class Game:
    def __init__(self,A,k,domain,exits=()):
        n=len(A)
        self.ns=[list(bits(m)) for m in A]
        self.k=k
        self.S=np.full((n,)*k,domain,dtype=np.uint32)
        d=np.array([domain&~a for a in A],dtype=np.uint32)
        for ax in range(k):
            sh=[1]*k
            sh[ax]=n
            self.S&=d.reshape(sh)
        self.ex=np.zeros_like(self.S)
        for t,watch in exits:
            blind=np.ones((n,)*k,dtype=bool)
            for ax in range(k):
                sh=[1]*k
                sh[ax]=n
                blind&=np.array([not(watch>>i&1) for i in range(n)]).reshape(sh)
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
        for i,tab in enumerate(self.tabs):
            d|=tab[(s>>(8*i))&255]
        return d
    def step(self,s):
        z=self.dil(s)
        for ax in range(self.k):
            a=np.moveaxis(z,ax,0)
            z=np.moveaxis(np.stack([np.bitwise_and.reduce(a[l],axis=0) for l in self.ns]),0,ax)
        return self.S&z
    def wins(self,start=None):
        s=self.S
        while True:
            if np.any((s if start is None else s[start])==0):
                return True
            t=self.step(s)
            if np.array_equal(s,t):
                return False
            s=t

# All P6s through a new vertex split into two anticomplete old arms
# of lengths 0+5, 1+4 or 2+3. Bit-parallel enumeration of all types.
# If g--b is also prescribed, forbid a four-vertex arm starting at b.
@lru_cache(None)
def truth(n):
    f=(1<<(1<<n))-1
    return f,[(f//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]

def admiss(A,entrance):
    n=len(A)
    f,W=truth(n)
    allow=f^1
    arm=[[] for _ in range(6)]
    def walk(v,q,m,avail,closed,k):
        nonlocal allow
        if k==5 or (k==4 and entrance):
            allow&=~q
        if k<5:
            arm[k].append((m,closed,q))
            for w in bits(A[v]&avail):
                walk(w,q&~W[w],m|(1<<w),avail&~A[v]&~(1<<w),closed|A[w],k+1)
    for v in range(n):
        walk(v,W[v],1<<v,((1<<n)-1)^(1<<v),A[v],1)
    for k in (1,2):
        for m,c,a in arm[k]:
            if a&allow:
                bad=0
                for m2,c2,b in arm[5-k]:
                    if not c&m2:
                        bad|=b
                allow&=~(bad&a)
    return bits(allow)

@lru_cache(None)
def patterns(h,k):
    # Fixed vertices are a hole 0..h-1 and an isolated max-degree
    # vertex h. k free vertices are labeled h+1,...,h+k.
    out=set()
    for p in permutations(range(h+1+k),6):
        if p[0]>p[-1] or not all(v in p for v in range(h+1,h+1+k)):
            continue
        ls=[]
        for i,j in C(range(6),2):
            a,b=sorted((p[i],p[j]))
            edge=j==i+1
            if b<=h:
                if (b<h and (a-b)%h in (1,h-1))!=edge:
                    break
            else:
                ls.append((a,b,-1 if edge else 1))
        else:
            out.add(tuple(sorted(ls)))
    return sorted(out)

class Case:
    def __init__(self,n,d,h):
        self.n=n
        self.full=(1<<n)-1
        self.V=V=range(n)
        self.s=Minisat22(bootstrap_with=[[1]])
        self.top=1
        self.E=E=[[1]*n for _ in V]
        self.conjs={}
        self.starts={}
        B=tuple(range(h))
        g=h
        L=tuple(range(h+1,h+1+d))
        R=tuple(range(h+1+d,n))
        for u,v in C(V,2):
            if v<h:
                e=1 if (v-u)%h in (1,h-1) else -1
            elif v==g or u==g:
                e=1 if v in L else -1
            else:
                e=self.new()
            E[u][v]=E[v][u]=e
        edges=list(C(V,2))
        def lex(p):
            pre=1
            for u,v in edges:
                a,b=E[u][v],E[p[u]][p[v]]
                if a==b:
                    continue
                self.cl([-pre,a,-b])
                z=self.new()
                self.cl([-pre,-a,-b,z])
                self.cl([-pre,a,b,z])
                pre=z
        for blk in (L,R):
            for u,v in zip(blk,blk[1:]):
                p=list(V)
                p[u],p[v]=v,u
                lex(p)
        for off,sg in product(range(h),(-1,1)):
            p=list(V)
            for u in B:
                p[u]=(off+sg*u)%h
            lex(p)
        for u in V:
            ls=[E[u][v] for v in V if u!=v]
            bound=d-ls.count(1)
            ls=[x for x in ls if abs(x)!=1]
            if bound<0:
                self.cl([])
            elif bound<len(ls):
                enc=CardEnc.atmost(lits=ls,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.s.append_formula(enc.clauses)
        for u,v in permutations(V,2):
            self.cl([self.AND([E[u][w],-E[v][w]]) for w in V if w not in (u,v)])
        for k in (1,2):
            for ext in C(L+R,k):
                vs=B+(g,)+ext
                for pat in patterns(h,k):
                    self.cl([sg*E[vs[u]][vs[v]] for u,v,sg in pat])
        for X in C(V,2):
            self.register(X)
    def new(self):
        self.top+=1
        return self.top
    def cl(self,ls):
        a=set(ls)
        if 1 in a or any(-l in a for l in a):
            return
        a.discard(-1)
        self.s.add_clause(sorted(a,key=abs))
    def AND(self,ls):
        a=set(ls)
        if -1 in a or any(-l in a for l in a):
            return -1
        a.discard(1)
        if len(a)<2:
            return next(iter(a),1)
        key=tuple(sorted(a))
        if key not in self.conjs:
            z=self.conjs[key]=self.new()
            for l in a:
                self.cl([-z,l])
        return self.conjs[key]
    def register(self,X):
        if X not in self.starts:
            ls=self.starts[X]=[]
            for r in self.V:
                a=self.AND([-self.E[x][r] for x in X])
                z=self.new() if a!=-1 else -1
                self.cl([-z,a])
                ls.append(z)
            self.cl(ls)
    def run(self,pool,end):
        E=self.E
        while monotonic()<end:
            self.s.conf_budget(600)
            ok=self.s.solve_limited()
            if ok is None:
                continue
            if not ok:
                return True
            M=self.s.get_model()
            A=[sum(1<<v for v,e in enumerate(row) if (M[abs(e)-1]>0)==(e>0)) for row in E]
            cs=list(comps(A,self.full))
            if len(cs)>1:
                for m in cs:
                    self.cl([E[u][v] for u in bits(m) for v in bits(self.full^m)])
                continue
            ps=list(islice(paths(A),60))
            if ps:
                for p in ps:
                    self.cl([E[p[i]][p[j]]*(-1 if j==i+1 else 1) for i,j in C(range(6),2)])
                continue
            cuts=0
            for u in self.V:
                rem=self.full^A[u]
                if all(one(A,c) for c in comps(A,rem)):
                    # Preserve the exact residual, not an arbitrary
                    # induced subgraph of a dismantlable graph.
                    self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for v in self.V if v!=u]+
                            [E[v][w]*(-1 if A[v]>>w&1 else 1) for v,w in C(bits(rem),2)])
                    cuts+=1
            if cuts:
                continue
            g=Game(A,2,self.full)
            after=g.step(g.S)
            win=[X for X in CR(self.V,2) if not after[X]]
            if win:
                trap=self.full^g.dil(g.S)
                for X in sorted(win,key=lambda X:int(g.S[X]).bit_count())[:6]:
                    self.register(X)
                    pending=int(g.S[X])
                    if pending:
                        for Y in product(*(g.ns[x] for x in X)):
                            caught=pending&int(trap[Y])
                            for r in bits(caught):
                                self.cl([-self.starts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]+
                                        [self.AND([E[r][v]]+[-E[y][v] for y in Y]) for v in self.V])
                            pending&=~caught
                            if not pending:
                                break
                    assert not pending
                continue
            if not g.wins():
                assert not folds(A)
                insert(pool,A)
            self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in C(self.V,2)])
        return False

def insert(pool,A):
    vs=range(len(A))
    ds=tuple(sorted(a.bit_count() for a in A))
    F=nx.Graph()
    F.add_nodes_from(vs)
    F.add_edges_from((u,v) for u,v in C(vs,2) if A[u]>>v&1)
    if not any(nx.is_isomorphic(F,G) for B,G in pool[ds]):
        pool[ds].append((A,F))
        return True
    return False

def objects(pool):
    return [p for bucket in pool.values() for p in bucket]

def certify(A):
    n=len(A)
    full=(1<<n)-1
    sat=sum(1<<u for u in range(n) if A[u].bit_count()==8)
    fs=folds(A)
    resistant=[]
    counts=Counter()
    for t in admiss(A,True):
        if t&sat or t.bit_count()>6:
            continue
        if all(one(A,m) for m in comps(A,full^t)):
            counts['stationary entrance']+=1
            continue
        # The guard and the portal are n and n+1, respectively.
        B=attach(attach(A,0),t|(1<<n))
        if Game(B,2,full).wins():
            counts['mobile while guarded']+=1
        else:
            resistant.append(t)
    nr=len(resistant)
    while resistant:
        if any(not any(t>>u&1 and not(t>>v&1) for t in resistant) for u,v in fs):
            return 'inseparable residual fold',nr,counts,[]
        exits=[(t,t|(1<<n)) for t in resistant]
        keep=[]
        for t in resistant:
            B=attach(attach(A,0),t|(1<<n))
            if Game(B,3,full,exits).wins(start=n):
                counts['guard release']+=1
            else:
                keep.append(t)
        if keep==resistant:
            return 'unresolved',nr,counts,keep
        resistant=keep
    return ('guard release' if nr else 'no resistant entrance'),nr,counts,[]

previous={}
for n in range(10,14):
    pool=defaultdict(list)
    undone=[]
    for d in range(3,min(7,n-5)+1):
        for h in range(4,min(6,n-d-1)+1):
            q=Case(n,d,h)
            try:
                sec=10 if n<13 else 17
                ok=q.run(pool,min(start+187,monotonic()+sec))
                if not ok:
                    undone.append((d,h))
            finally:
                q.s.delete()
    kernels=len(objects(pool))
    for A,F in objects(previous):
        sat=sum(1<<v for v,a in enumerate(A) if a.bit_count()==8)
        for t in admiss(A,False):
            if t.bit_count()<=7 and not t&sat and any(not t&~a for a in A):
                insert(pool,attach(A,t))
    print("order",n,"irreducible kernels",kernels,"including reverse folds",len(objects(pool)),
          "unfinished kernel cases",undone,"elapsed",round(monotonic()-start,1),flush=True)
    if n==13:
        outcomes=Counter()
        ent=Counter()
        nrhist=Counter()
        left=[]
        for A,F in objects(pool):
            tag,nr,counts,ts=certify(A)
            outcomes[tag]+=1
            ent.update(counts)
            nrhist[nr]+=1
            if ts:
                left.append((nx.to_graph6_bytes(F,header=False).strip().decode(),ts))
        print("13-vertex residuals, degree-seven ambient graph: exact outcomes",dict(outcomes),
              "initial resistant-type counts",dict(sorted(nrhist.items())),
              "entrance tests",dict(ent),"unresolved graph6 and entrance masks",left,
              "elapsed",round(monotonic()-start,1),flush=True)
    previous=pool
```
