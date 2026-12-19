```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Strengthen the stationary-guard filter for the C6 search. If H is
# a component of G-N[g], some neighbor b of g has nonempty type T in H.
# The two mobile cops may use b, but the confined robber may not.
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v

def comps(A,m):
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

def p6(A):
    def rec(p,m):
        u=p[-1]
        if len(p)==6:
            if p[0]<u:
                yield p
        else:
            for v in bits(m&A[u]):
                yield from rec(p+(v,),m&~A[u]&~(1<<v))
    for u in range(len(A)):
        yield from rec((u,),((1<<len(A))-1)^(1<<u))

def chordal(A,m):
    while m:
        for u in bits(m):
            ns=A[u]&m&~(1<<u)
            if all(not(ns&~A[v]) for v in bits(ns)):
                m^=1<<u
                break
        else:
            return False
    return True

def one(A,m):
    while m.bit_count()>1:
        for u in bits(m):
            if any(not (m&A[u]&~A[v]) for v in bits(m&A[u]&~(1<<u))):
                m^=1<<u
                break
        else:
            return False
    return True

class Game2:
    def __init__(self,A,domain):
        self.A=A
        n=len(A)
        self.ns=[list(bits(m)) for m in A]
        t=np.array([domain&~m for m in A],dtype=np.uint32)
        self.S=t[:,None]&t[None,:]
        self.tabs=[]
        for i in range(0,n,8):
            t=[0]*256
            for b in range(1,256):
                j=i+(b&-b).bit_length()-1
                t[b]=t[b&(b-1)]|(A[j] if j<n else 0)
            self.tabs.append(np.array(t,dtype=np.uint32))
    def dil(self,s):
        z=np.zeros_like(s)
        for i,tab in enumerate(self.tabs):
            z|=tab[(s>>(8*i))&255]
        return z
    def step(self,s):
        z=self.dil(s)
        z=np.stack([np.bitwise_and.reduce(z[l],axis=0) for l in self.ns])
        z=np.stack([np.bitwise_and.reduce(z[:,l],axis=1) for l in self.ns],axis=1)
        return self.S&z
    def escapes(self):
        s=self.S
        while np.all(s):
            t=self.step(s)
            if np.array_equal(t,s):
                return True
            s=t
        return False

# Forbid T restricted to a 4- or 5-set exactly when it gives a P6
# containing the entrance edge gb or containing b alone, respectively.
def table(k):
    z=defaultdict(set)
    ed=list(C(range(k),2))
    if k==4:
        pp=((5,4)+p for p in permutations(range(k)))
    else:
        pp=permutations(range(6))
    for p in pp:
        if k==5 and p[0]>p[-1]:
            continue
        idx=[p.index(i) for i in range(6)]
        graph=sum((abs(idx[i]-idx[j])==1)<<b for b,(i,j) in enumerate(ed))
        adj=sum((abs(idx[k]-idx[i])==1)<<i for i in range(k))
        z[graph].add(adj)
    return z
TABLE={k:table(k) for k in (4,5)}

@lru_cache(None)
def typebase(n):
    nbits=1<<n
    full=(1<<nbits)-1
    withv=[(full//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    return full,withv

def entrances(A):
    n=len(A)
    full,W=typebase(n)
    allowed=full^1
    for k in (4,5):
        pairs=list(C(range(k),2))
        for vs in C(range(n),k):
            code=sum(((A[vs[i]]>>vs[j])&1)<<a for a,(i,j) in enumerate(pairs))
            for forbidden in TABLE[k].get(code,()):
                bad=full
                for j,v in enumerate(vs):
                    bad&=W[v] if forbidden>>j&1 else full^W[v]
                allowed&=~bad
    return list(bits(allowed))

def inspect(A,check=False):
    n=len(A)
    full=(1<<n)-1
    ts=entrances(A)
    hist=Counter()
    for t in ts:
        if all(one(A,m) for m in comps(A,full^t)):
            hist['b_stationary']+=1
            continue
        H=[a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]
        if Game2(H,full).escapes():
            hist['resists_b']+=1
        else:
            hist['b_mobile']+=1
    if check:
        allow=set(ts)
        for t in range(1,1<<n):
            H=[a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(3<<n),3<<n]
            assert (t in allow)==(next(p6(H),None) is None)
    return len(ts),hist

class Case:
    def __init__(self,n,d,h):
        self.V=V=range(n)
        self.n=n
        self.full=(1<<n)-1
        self.s=Minisat22(bootstrap_with=[[1]])
        self.top=1
        self.E=E=[[1]*n for _ in V]
        self.starts={}
        self.conjs={}
        self.hist=Counter()
        L=range(1,d+1)
        B=range(d+1,d+h+1)
        R=range(d+h+1,n)
        for u,v in C(V,2):
            if u==0:
                e=1 if v in L else -1
            elif u in B and v in B:
                e=1 if (v-u)%h in (1,h-1) else -1
            else:
                e=self.new()
            E[u][v]=E[v][u]=e
        edges=list(C(V,2))
        autos=[]
        for blk in (L,R):
            for u,v in zip(blk,blk[1:]):
                p=list(V)
                p[u],p[v]=p[v],p[u]
                autos.append(p)
        for t,s in product(range(h),(-1,1)):
            p=list(V)
            for i in range(h):
                p[B[i]]=B[(t+s*i)%h]
            autos.append(p)
        for p in autos:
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
        for u in V:
            ls=[E[u][v] for v in V if v!=u]
            bound=d-ls.count(1)
            ls=[x for x in ls if abs(x)!=1]
            if bound<0:
                self.cl([])
            elif bound<len(ls):
                enc=CardEnc.atmost(lits=ls,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.s.append_formula(enc.clauses)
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
        if len(a)<=1:
            return next(iter(a),1)
        key=tuple(sorted(a))
        if key not in self.conjs:
            self.conjs[key]=z=self.new()
            for l in a:
                self.cl([-z,l])
        return self.conjs[key]
    def run(self,limit,pool):
        E=self.E
        while monotonic()<limit:
            self.s.conf_budget(600)
            ok=self.s.solve_limited()
            if ok is None:
                continue
            if not ok:
                return True
            model=self.s.get_model()
            A=[sum(1<<v for v,e in enumerate(row) if (model[abs(e)-1]>0)==(e>0)) for row in E]
            cs=list(comps(A,self.full))
            if len(cs)>1:
                for m in cs:
                    self.cl([E[u][v] for u in bits(m) for v in bits(self.full^m)])
                continue
            bad=list(islice(p6(A),60))
            if bad:
                for p in bad:
                    self.cl([E[p[i]][p[j]]*(-1 if j==i+1 else 1) for i,j in C(range(6),2)])
                continue
            cuts=0
            for u in self.V:
                rem=self.full^A[u]
                if chordal(A,rem):
                    self.cl([-E[u][v] for v in bits(A[u]) if u!=v]+
                            [E[v][w]*(-1 if A[v]>>w&1 else 1) for v,w in C(bits(rem),2)])
                    cuts+=1
            if cuts:
                continue
            game=Game2(A,self.full)
            after=game.step(game.S)
            win=[X for X in CR(self.V,2) if not after[X]]
            if win:
                win.sort(key=lambda X:(int(game.S[X]).bit_count(),X not in self.starts,X))
                trapped=self.full^game.dil(game.S)
                for X in win[:4]:
                    if X not in self.starts:
                        starts=[]
                        for r in self.V:
                            a=self.AND([-E[x][r] for x in X])
                            if a==-1:
                                starts.append(-1)
                            else:
                                starts.append(self.new())
                                self.cl([-starts[-1],a])
                        self.cl(starts)
                        self.starts[X]=starts
                    pending=int(game.S[X])
                    if not pending:
                        continue
                    for Y in product(*(game.ns[x] for x in X)):
                        caught=pending&int(trapped[Y])
                        for r in bits(caught):
                            self.cl([-self.starts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]+
                                    [self.AND([E[r][z]]+[-E[y][z] for y in Y]) for z in self.V])
                        pending&=~caught
                        if not pending:
                            break
                    assert not pending
                continue
            if game.escapes():
                self.hist['evasion_models']+=1
                F=nx.Graph()
                F.add_nodes_from(self.V)
                F.add_edges_from((u,v) for u,v in C(self.V,2) if A[u]>>v&1)
                deg=tuple(sorted(dict(F.degree()).values()))
                if not any(nx.is_isomorphic(F,G) for G,B in pool[deg]):
                    pool[deg].append((F,A))
            self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in C(self.V,2)])
        return False

start=monotonic()
for n,cap in [(10,3),(11,4),(12,12),(13,8)]:
    pool=defaultdict(list)
    hist=Counter()
    classes=[]
    for d in range(3,n-4):
        for h in range(4,min(6,n-1-d)+1):
            q=Case(n,d,h)
            try:
                ans=q.run(monotonic()+cap,pool)
                classes.append((d,h,ans))
                hist.update(q.hist)
            finally:
                q.s.delete()
    counts=Counter()
    types=Counter()
    examples=[]
    for bucket in pool.values():
        for F,A in bucket:
            nt,z=inspect(A,check=(n==10))
            counts[(bool(z['b_mobile']),bool(z['resists_b']))]+=1
            types.update(z)
            if n<=11 or z['resists_b'] and len(examples)<2:
                examples.append((sorted(F.edges()),nt,dict(z)))
    print("H order",n,"exhausted",sum(b for d,h,b in classes),"/",len(classes),
          "unfinished",[(d,h) for d,h,b in classes if not b],
          "hard classes",sum(counts.values()),"classes by (some mobile-only win, some resistant entrance)",
          dict(counts),"entrances",dict(types),"examples",examples,
          "elapsed",round(monotonic()-start,1),flush=True)
```
