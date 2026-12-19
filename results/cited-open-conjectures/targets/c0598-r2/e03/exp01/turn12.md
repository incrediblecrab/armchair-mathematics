```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Finish the order-12 residual classification. A failure at this
# order would matter for the smallest remaining full graphs (n=19).
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def components(A,m):
    while m:
        f=seen=m&-m
        while f:
            a=0
            for u in bits(f):
                a|=A[u]
            f=a&m&~seen
            seen|=f
        yield seen
        m^=seen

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

def chordal(A,m):
    while m:
        for u in bits(m):
            ns=m&A[u]&~(1<<u)
            if all(not(ns&~A[v]) for v in bits(ns)):
                m^=1<<u
                break
        else:
            return False
    return True

def dismantles(A,m):
    while m.bit_count()>1:
        for u in bits(m):
            if any(not(m&A[u]&~A[v]) for v in bits(m&A[u]&~(1<<u))):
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
        self.ex=np.zeros_like(self.S)
        for ax in range(k):
            shape=[1]*k
            shape[ax]=n
            self.S&=np.array([domain&~m for m in A],dtype=np.uint32).reshape(shape)
        for origins,watchers in exits:
            blind=np.ones((n,)*k,dtype=bool)
            for ax in range(k):
                shape=[1]*k
                shape[ax]=n
                blind&=np.array([not(watchers>>u&1) for u in range(n)]).reshape(shape)
            self.ex[blind]|=origins
        self.tabs=[]
        for off in range(0,n,8):
            t=[0]*256
            for m in range(1,256):
                j=(m&-m).bit_length()-1+off
                t[m]=t[m&(m-1)]|(A[j] if j<n else 0)
            self.tabs.append(np.array(t,dtype=np.uint32))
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
        steps=1
        while True:
            if np.any((s if start is None else s[start])==0):
                return steps
            t=self.step(s)
            if np.array_equal(s,t):
                return None
            s=t
            steps+=1

def type_table(k):
    z=defaultdict(set)
    pp=((5,4)+p for p in permutations(range(k))) if k==4 else permutations(range(6))
    edges=list(C(range(k),2))
    for p in pp:
        if k==5 and p[0]>p[-1]:
            continue
        pos=[p.index(v) for v in range(6)]
        code=sum((abs(pos[u]-pos[v])==1)<<i for i,(u,v) in enumerate(edges))
        t=sum((abs(pos[k]-pos[v])==1)<<v for v in range(k))
        z[code].add(t)
    return z
tables={k:type_table(k) for k in (4,5)}

def entrances(A):
    n=len(A)
    full=(1<<(1<<n))-1
    W=[(full//((1<<(1<<v))+1))<<(1<<v) for v in range(n)]
    allow=full^1
    for k in (4,5):
        e=list(C(range(k),2))
        for vs in C(range(n),k):
            code=sum(((A[vs[u]]>>vs[v])&1)<<i for i,(u,v) in enumerate(e))
            for t in tables[k].get(code,()):
                bad=full
                for j,v in enumerate(vs):
                    bad&=W[v] if t>>j&1 else ~W[v]
                allow&=~bad
    return list(bits(allow))

def local(A,t):
    n=len(A)
    return [a|(((t>>v)&1)<<(n+1)) for v,a in enumerate(A)]+[3<<n,t|(3<<n)]

def certify(A):
    n=len(A)
    full=(1<<n)-1
    ts=entrances(A)
    hist=Counter()
    resistant=[]
    for t in ts:
        if all(dismantles(A,m) for m in components(A,full^t)):
            hist['stationary entrance']+=1
        elif Game(local(A,t),2,full).win() is not None:
            hist['two mobile, g stays']+=1
        else:
            resistant.append(t)
    if resistant:
        # All actual entrances must be among these types, or the preceding
        # test already wins. Allow every such exit, including absent types,
        # and permit the cops to use just one known representative.
        exits=[(t,t|(1<<n)) for t in resistant]
        for t in resistant:
            turns=Game(local(A,t),3,full,exits).win(start=n)
            hist['release '+str(turns)]+=1
    return len(ts),hist,resistant

class Case:
    def __init__(self,n,d,h):
        self.V=V=range(n)
        self.full=(1<<n)-1
        self.top=1
        self.s=Minisat22(bootstrap_with=[[1]])
        self.E=E=[[1]*n for _ in V]
        self.starts={}
        self.conjs={}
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
                p[u],p[v]=p[v],p[u]
                lex(p)
        for shift,sign in product(range(h),(-1,1)):
            p=list(V)
            for u in range(h):
                p[B[u]]=B[(shift+sign*u)%h]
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
    def new(self):
        self.top+=1
        return self.top
    def cl(self,lits):
        q=set(lits)
        if 1 in q or any(-l in q for l in q):
            return
        q.discard(-1)
        self.s.add_clause(sorted(q,key=abs))
    def conj(self,lits):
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
    def run(self,end,pool):
        E=self.E
        counts=Counter()
        while monotonic()<end:
            self.s.conf_budget(800)
            ok=self.s.solve_limited()
            if ok is None:
                continue
            if not ok:
                return True,counts
            model=self.s.get_model()
            A=[sum(1<<v for v,e in enumerate(row) if (model[abs(e)-1]>0)==(e>0)) for row in E]
            cs=list(components(A,self.full))
            if len(cs)>1:
                for m in cs:
                    self.cl([E[u][v] for u in bits(m) for v in bits(self.full^m)])
                continue
            bad=list(islice(paths(A),80))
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
            g=Game(A,2,self.full)
            after=g.step(g.S)
            win=[X for X in CR(self.V,2) if not after[X]]
            if win:
                win.sort(key=lambda X:(int(g.S[X]).bit_count(),X not in self.starts,X))
                trap=self.full^g.dil(g.S)
                for X in win[:4]:
                    if X not in self.starts:
                        ls=self.starts[X]=[]
                        for r in self.V:
                            a=self.conj([-E[x][r] for x in X])
                            l=self.new() if a!=-1 else -1
                            ls.append(l)
                            self.cl([-l,a])
                        self.cl(ls)
                    pending=int(g.S[X])
                    if not pending:
                        continue
                    for Y in product(*(g.ns[x] for x in X)):
                        caught=pending&int(trap[Y])
                        for r in bits(caught):
                            self.cl([-self.starts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]+
                                    [self.conj([E[r][v]]+[-E[y][v] for y in Y]) for v in self.V])
                        pending&=~caught
                        if not pending:
                            break
                    assert not pending
                continue
            if g.win() is None:
                counts['evasion models']+=1
                F=nx.Graph()
                F.add_nodes_from(self.V)
                F.add_edges_from((u,v) for u,v in C(self.V,2) if A[u]>>v&1)
                ds=tuple(sorted(dict(F.degree()).values()))
                if not any(nx.is_isomorphic(F,G) for G,B in pool[ds]):
                    pool[ds].append((F,A))
                    counts['new classes']+=1
            self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in C(self.V,2)])
        return False,counts

start=monotonic()
n=12
pool=defaultdict(list)
done=[]
for d,h in [(5,4)]+[(d,h) for d in range(3,n-4) for h in range(4,min(6,n-1-d)+1)
                     if (d,h)!=(5,4)]:
    q=Case(n,d,h)
    try:
        ok,counts=q.run(min(start+245,monotonic()+(140 if (d,h)==(5,4) else 25)),pool)
        done.append(ok)
        print("degree,hole",d,h,"exhausted",ok,dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
    finally:
        q.s.delete()
classes=Counter()
total=Counter()
for bucket in pool.values():
    for F,A in bucket:
        nt,hist,res=certify(A)
        assert sum(hist.values())==nt
        classes[len(res)]+=1
        total.update(hist)
        if res:
            print("resistant residual edges",sorted(F.edges()),"resistant masks",res,
                  "all-type exit test",dict(hist),flush=True)
print("exhausted cases",sum(done),"/",len(done),"hard classes by number of resistant entrances",
      dict(sorted(classes.items())),"exact entrance outcomes",dict(total),
      "elapsed",round(monotonic()-start,1),flush=True)
```
