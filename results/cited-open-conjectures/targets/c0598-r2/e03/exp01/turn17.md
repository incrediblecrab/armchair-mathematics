```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Direct full-graph search at the first unexcluded order, 21. At this
# order Delta=7 is necessary. For each of the eight unexcluded cores,
# propagate a witnessed P6 clause to all relabelings of its one or two
# free vertices. All free-free and core-free edges remain SAT variables.
ROOTS=[
 (4,'cross',(0,18,0,36)),(4,'cross',(18,36,18,36)),
 (5,'bridge',(9,31)),(5,'bridge',(18,31)),
 (5,'cross',(0,18,36,18,36)),(5,'cross',(18,18,18,18,18)),
 (6,'cross',(0,18,36,0,18,36)),(6,'cross',(18,36,18,36,18,36))]
N=21
V=range(N)
FULL=(1<<N)-1

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [a|(((t>>v)&1)<<n) for v,a in enumerate(A)]+[t|(1<<n)]

def core(h,kind,w):
    A=ring(6)+[a<<6 for a in ring(h)]
    if kind=='bridge':
        return attach(A,w[0]|(w[1]<<6))
    for j,t in enumerate(w,6):
        A[j]|=t
        for v in bits(t):
            A[v]|=1<<j
    return A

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

class Game:
    def __init__(self,A,k):
        n=len(A)
        self.full=(1<<n)-1
        self.ns=[list(bits(m)) for m in A]
        self.k=k
        S=self.S=np.full((n,)*k,self.full,dtype=np.uint32)
        d=np.array([self.full^a for a in A],dtype=np.uint32)
        for ax in range(k):
            shape=[1]*k
            shape[ax]=n
            S&=d.reshape(shape)
        self.tabs=[]
        for off in range(0,n,8):
            t=[0]*256
            for m in range(1,256):
                j=(m&-m).bit_length()-1+off
                t[m]=t[m&(m-1)]|(A[j] if j<n else 0)
            self.tabs.append(np.array(t,dtype=np.uint32))
    def dil(self,s):
        d=np.zeros_like(s)
        for off,t in enumerate(self.tabs):
            d|=t[(s>>(8*off))&255]
        return d
    def step(self,s):
        t=self.dil(s)
        for ax in range(self.k):
            a=np.moveaxis(t,ax,0)
            t=np.moveaxis(np.stack([np.bitwise_and.reduce(a[l],axis=0) for l in self.ns]),0,ax)
        return self.S&t
    def fixed(self):
        s=self.S
        while True:
            t=self.step(s)
            if np.array_equal(s,t):
                return t
            s=t

def station(A):
    @lru_cache(None)
    def wins(m,k):
        vs=list(bits(m))
        B=[sum(1<<j for j,v in enumerate(vs) if A[u]>>v&1) for u in vs]
        return bool(np.any(Game(B,k).fixed()==0))
    for k in (2,1):
        for X in C(V,k):
            rem=FULL
            for x in X:
                rem&=~A[x]
            if all(wins(m,3-k) for m in comps(A,rem)):
                return X
    return None

class Case:
    def __init__(self,K):
        self.K=K
        self.h=h=len(K)
        self.ext=list(range(h,N))
        self.top=1
        self.s=Minisat22(bootstrap_with=[[1]])
        E=self.E=[[1]*N for _ in V]
        self.cross_patterns=set()
        self.conjs={}
        self.starts={}
        self.count=Counter()
        for u,v in C(V,2):
            E[u][v]=E[v][u]=(1 if K[u]>>v&1 else -1) if v<h else self.new()
        for u in range(h,N-1):
            pre=1
            for w in V:
                if w in (u,u+1):
                    continue
                a,b=E[u][w],E[u+1][w]
                self.cl([-pre,a,-b])
                z=self.new()
                self.cl([-pre,-a,-b,z])
                self.cl([-pre,a,b,z])
                pre=z
        for u in V:
            ls=[E[u][v] for v in V if u!=v]
            bound=7-ls.count(1)
            ls=[l for l in ls if abs(l)!=1]
            if bound<len(ls):
                enc=CardEnc.atmost(lits=ls,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.s.append_formula(enc.clauses)
        for u,v in permutations(V,2):
            self.cl([self.AND([E[u][w],-E[v][w]]) for w in V if w not in (u,v)])
        # Necessity of all three opposite-pair missed-hole signatures,
        # projected onto nonempty C6 types only. Enumerate actual
        # multiplicities, not just the presence of distinct colors.
        def typ(v,t):
            return self.AND([E[i][v] if t>>i&1 else -E[i][v] for i in range(6)])
        colors=(9,18,36)
        counts={}
        for t in (0,)+colors:
            ls=[typ(v,t) for v in range(6,N)]
            for k in range(1,7):
                bound=k-ls.count(1)
                vs=[l for l in ls if abs(l)!=1]
                if bound<=0:
                    lit=1
                elif bound>len(vs):
                    lit=-1
                else:
                    lit=self.new()
                    enc=CardEnc.atleast(lits=vs,bound=bound,top_id=self.top,encoding=EncType.seqcounter)
                    self.top=max(self.top,enc.nv)
                    for cl in enc.clauses:
                        self.cl([-lit]+cl)
                counts[t,k]=lit
        for shift in range(3):
            alts=[]
            for h0,kind,w in ROOTS:
                for sg in (-1,1):
                    def rot(t):
                        return sum(1<<((shift+sg*i)%6) for i in bits(t))
                    profile=Counter(rot(t) for t in w) if kind=='cross' else Counter({0:h0,rot(w[0]):1})
                    alts.append(self.AND([counts[t,k] for t,k in profile.items()]))
            self.cl(alts)
        # Exact one-vertex type table, including degree and saturated
        # folds in K+x. Reject impossible types by prefix trie.
        def valid(t):
            if t.bit_count()>7:
                return False
            B=attach(K,t)
            if any(a.bit_count()>8 for a in B):
                return False
            if any(B[u].bit_count()==8 and not(B[u]&~(1<<u)&~B[v])
                   for u,v in permutations(range(h+1),2)):
                return False
            return next(paths(B),None) is None
        good={t for t in range(1<<h) if valid(t)}
        def forbid(ts,prefix,i):
            if not ts:
                for x in self.ext:
                    self.cl([(-1 if prefix>>j&1 else 1)*E[j][x] for j in range(i)])
            elif i<h and len(ts)<1<<(h-i):
                a={t for t in ts if t>>i&1}
                forbid(ts-a,prefix,i+1)
                forbid(a,prefix|(1<<i),i+1)
        forbid(good,0,0)
        self.count['allowed_core_types']=len(good)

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

    def pathcuts(self,p):
        E=self.E
        ext=sorted(v for v in p if v>=self.h)
        if len(ext)>2:
            self.cl([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in C(range(6),2)])
            return
        q=tuple(self.h+ext.index(v) if v>=self.h else v for v in p)
        if q in self.cross_patterns:
            return
        self.cross_patterns.add(q)
        for perm in permutations(self.ext,len(ext)):
            z=[v if v<self.h else perm[v-self.h] for v in q]
            self.cl([(-1 if j==i+1 else 1)*E[z[i]][z[j]] for i,j in C(range(6),2)])

    def run(self,end):
        E=self.E
        while monotonic()<end:
            self.s.conf_budget(600)
            ok=self.s.solve_limited()
            if ok is None:
                continue
            if not ok:
                return 'UNSAT'
            M=self.s.get_model()
            A=[sum(1<<v for v,l in enumerate(row) if (M[abs(l)-1]>0)==(l>0)) for row in E]
            self.count['models']+=1
            cc=list(comps(A,FULL))
            if len(cc)>1:
                for c in cc:
                    self.cl([E[u][v] for u in bits(c) for v in bits(FULL^c)])
                self.count['disconnected']+=1
                continue
            ps=list(islice(paths(A),96))
            if ps:
                for p in ps:
                    self.pathcuts(p)
                self.count['P6']+=1
                continue
            self.count['P6free']+=1
            for u in V:
                rem=FULL^A[u]
                cc=list(comps(A,rem))
                if all(m.bit_count()<=12 for m in cc):
                    # Keeping these neighbors, and all cross-component
                    # nonedges, keeps every residual component small.
                    self.cl([-E[u][v] for v in bits(A[u]) if u!=v]+
                            [E[v][w] for i,m in enumerate(cc) for j in range(i)
                             for v in bits(m) for w in bits(cc[j])])
                    self.count['small_guard_components']+=1
                    break
            else:
                g=Game(A,3)
                after=g.step(g.S)
                Xs=list(CR(V,3))
                win=sorted((X for X in Xs if not after[X]),key=lambda X:int(g.S[X]).bit_count())
                if win:
                    trapped=FULL^g.dil(g.S)
                    for X in win[:8]:
                        if X not in self.starts:
                            ls=self.starts[X]=[]
                            for r in V:
                                a=self.AND([-E[x][r] for x in X])
                                z=self.new() if a!=-1 else -1
                                self.cl([-z,a])
                                ls.append(z)
                            self.cl(ls)
                        pending=int(g.S[X])
                        if pending:
                            for Y in product(*(g.ns[x] for x in X)):
                                killed=pending&int(trapped[Y])
                                for r in bits(killed):
                                    self.cl([-self.starts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]+
                                            [self.AND([E[r][v]]+[-E[y][v] for y in Y]) for v in V])
                                pending&=~killed
                                if not pending:
                                    break
                        assert not pending
                    self.count['two_turn_reject']+=1
                    continue
                guards=station(A)
                if guards is not None:
                    self.count['stationary_reject']+=1
                else:
                    stable=g.fixed()
                    if all(stable[X] for X in Xs):
                        assert np.array_equal(stable,g.step(stable)) and next(paths(A),None) is None
                        print('COUNTEREXAMPLE adjacency',[[v for v in bits(a) if v!=u] for u,a in enumerate(A)])
                        print('P6 count 0; safe masks in CR(range(21),3) order',
                              [int(stable[X]) for X in Xs],flush=True)
                        return 'COUNTEREXAMPLE'
                    self.count['unrestricted_reject']+=1
                self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in C(V,2)])
        return 'LIMIT'

start=monotonic()
for r in ROOTS:
    q=Case(core(*r))
    try:
        status=q.run(min(start+245,monotonic()+26))
        print('order 21',r,status,dict(q.count),'elapsed',round(monotonic()-start,1),flush=True)
        if status=='COUNTEREXAMPLE':
            break
    finally:
        q.s.delete()
```
