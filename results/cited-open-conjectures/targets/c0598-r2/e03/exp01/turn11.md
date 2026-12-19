```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Resolve the only degree-5 core/size not excluded by the preceding
# packing computation: 18 vertices, C6 plus a missed C4, cross masks
# (0,18,0,36). All edges not fixed by a first-layer profile remain free.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def ring(h):
    return [(1<<i)|(1<<((i+1)%h))|(1<<((i-1)%h)) for i in range(h)]

def attach(A,t):
    n=len(A)
    return [a|(((t>>i)&1)<<n) for i,a in enumerate(A)]+[t|(1<<n)]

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

def endpoint_length(A):
    def walk(v,m):
        return 1+max((walk(w,m&~A[v]&~(1<<w)) for w in bits(A[v]&m)),default=0)
    return walk(len(A)-1,(1<<(len(A)-1))-1)

def comps(A,m):
    while m:
        seen=f=m&-m
        while f:
            q=0
            for u in bits(f):
                q|=A[u]
            f=q&m&~seen
            seen|=f
        yield seen
        m^=seen

class SAT:
    def __init__(self):
        self.s=Minisat22(bootstrap_with=[[1]])
        self.top=1
        self.conjs={}
    def new(self):
        self.top+=1
        return self.top
    def cl(self,lits):
        q=set(lits)
        if 1 in q or any(-l in q for l in q):
            return
        q.discard(-1)
        self.s.add_clause(sorted(q,key=abs))
    def card(self,lits,k,lower=False):
        k-=lits.count(1)
        ls=[l for l in lits if abs(l)!=1]
        if (lower and k<=0) or (not lower and k>=len(ls)):
            return
        if (lower and k>len(ls)) or (not lower and k<0):
            self.cl([])
            return
        fn=CardEnc.atleast if lower else CardEnc.atmost
        enc=fn(lits=ls,bound=k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,enc.nv)
        self.s.append_formula(enc.clauses)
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
    def solve(self,deadline):
        while monotonic()<deadline:
            self.s.conf_budget(1000)
            ok=self.s.solve_limited()
            if ok is not None:
                return ok
        return None

class Game:
    def __init__(self,A,k):
        self.A=A
        self.ns=[list(bits(m)) for m in A]
        n=len(A)
        self.full=(1<<n)-1
        self.k=k
        safe=np.array([self.full^m for m in A],dtype=np.uint32)
        self.S=np.full((n,)*k,self.full,dtype=np.uint32)
        for ax in range(k):
            sz=[1]*k
            sz[ax]=n
            self.S&=safe.reshape(sz)
        self.tab=[]
        for off in range(0,n,8):
            t=[0]*256
            for m in range(1,256):
                j=off+(m&-m).bit_length()-1
                t[m]=t[m&(m-1)]|(A[j] if j<n else 0)
            self.tab.append(np.array(t,dtype=np.uint32))
    def dil(self,s):
        d=np.zeros_like(s)
        for i,t in enumerate(self.tab):
            d|=t[(s>>(8*i))&255]
        return d
    def step(self,s):
        d=self.dil(s)
        for ax in range(self.k):
            a=np.moveaxis(d,ax,0)
            d=np.moveaxis(np.stack([np.bitwise_and.reduce(a[l],axis=0) for l in self.ns]),0,ax)
        return self.S&d
    def fixed(self):
        s=self.S
        while True:
            z=self.step(s)
            if np.array_equal(s,z):
                return s
            assert np.all((s&z)==z)
            s=z

def stationary(A):
    n=len(A)
    full=(1<<n)-1
    @lru_cache(None)
    def kcop(m,k):
        vs=list(bits(m))
        B=[sum(1<<j for j,v in enumerate(vs) if A[u]>>v&1) for u in vs]
        return bool(np.any(Game(B,k).fixed()==0))
    for k in (2,1):
        for X in C(range(n),k):
            rem=full
            for x in X:
                rem&=~A[x]
            if all(kcop(m,3-k) for m in comps(A,rem)):
                return X
    return None

K=ring(6)+[m<<6 for m in ring(4)]
for j,t in enumerate((0,18,0,36),6):
    K[j]|=t
    for v in bits(t):
        K[v]|=1<<j
D=5
N=18
h=len(K)
V=range(N)
cap=[D+1-a.bit_count() for a in K]
fold=[(u,v) for u,v in permutations(range(h),2) if not(K[u]&~(1<<u)&~K[v])]
L={}
W={}
for t in range(1,1<<h):
    if t.bit_count()>D or any(not cap[u] for u in bits(t)):
        continue
    B=attach(K,t)
    if next(paths(B),None) is None:
        l=L[t]=endpoint_length(B)
        W[t]=1+(D-t.bit_count())*sum((D-1)**i for i in range(5-l))
assert len(L)==89 and sum(w>1 for w in W.values())==17

def master():
    s=SAT()
    copies={}
    for t in L:
        ls=copies[t]=[s.new() for _ in range(min(cap[u] for u in bits(t)))]
        for a,b in zip(ls,ls[1:]):
            s.cl([-b,a])
    for u,c in enumerate(cap):
        s.card([z for t,ls in copies.items() if t>>u&1 for z in ls],c)
    for u,v in fold:
        s.cl([ls[0] for t,ls in copies.items() if t>>u&1 and not(t>>v&1)])
    allc=[x for ls in copies.values() for x in ls]
    s.card(allc,N-h)
    weights=[]
    for t,ls in copies.items():
        for z in ls:
            weights.append(z)
            for _ in range(1,min(W[t],N-h)):
                a=s.new()
                s.cl([-a,z])
                weights.append(a)
    s.card(weights,N-h,True)
    return s,copies,allc

@lru_cache(None)
def pair(a,b):
    # flags: bit 0 means nonedge permitted, bit 1 means edge permitted.
    return sum((next(paths(attach(attach(K,a),b|(e<<h))),None) is None)<<e for e in (0,1))

def completion(ts,deadline,stats):
    H=ts+(0,)*(N-h-len(ts))
    q=SAT()
    E=[[1]*N for _ in V]
    starts={}
    try:
        for i,j in C(V,2):
            if j<h:
                e=1 if K[i]>>j&1 else -1
            elif i<h:
                e=1 if H[j-h]>>i&1 else -1
            else:
                a,b=H[i-h],H[j-h]
                flags=pair(min(a,b),max(a,b))
                if not flags:
                    stats['impossible_type_pair']+=1
                    return False
                e={1:-1,2:1}.get(flags)
                if e is None:
                    e=q.new()
            E[i][j]=E[j][i]=e
        # Each pair of identical core types can be ordered by a common
        # lexicographically maximal exterior labeling.
        for u in range(h,N-1):
            if H[u-h]!=H[u+1-h]:
                continue
            pre=1
            for w in V:
                if w in (u,u+1):
                    continue
                a,b=E[u][w],E[u+1][w]
                if a==b:
                    continue
                q.cl([-pre,a,-b])
                z=q.new()
                q.cl([-pre,-a,-b,z])
                q.cl([-pre,a,b,z])
                pre=z
        for u in V:
            q.card([E[u][v] for v in V if v!=u],D)
        for u,v in permutations(V,2):
            q.cl([q.AND([E[u][w],-E[v][w]]) for w in V if w not in (u,v)])
        while True:
            ok=q.solve(deadline)
            if ok is not True:
                return ok
            M=q.s.get_model()
            A=[sum(1<<j for j,e in enumerate(row) if (M[abs(e)-1]>0)==(e>0)) for row in E]
            stats['completion_models']+=1
            cc=list(comps(A,(1<<N)-1))
            if len(cc)>1:
                for m in cc:
                    q.cl([E[u][v] for u in bits(m) for v in bits(((1<<N)-1)^m)])
                stats['disconnected']+=1
                continue
            bad=list(islice(paths(A),64))
            if bad:
                for p in bad:
                    q.cl([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in C(range(6),2)])
                stats['has_P6']+=1
                continue
            assert max(a.bit_count()-1 for a in A)<=D
            assert all(A[u]&~(1<<u)&~A[v] for u,v in permutations(V,2))
            stats['connected_foldfree_P6free']+=1
            game=Game(A,3)
            z=game.step(game.S)
            Xs=list(CR(V,3))
            win=sorted((X for X in Xs if not z[X]),key=lambda X:int(game.S[X]).bit_count())
            if win:
                trapped=game.full^game.dil(game.S)
                for X in win[:5]:
                    if X not in starts:
                        ls=starts[X]=[]
                        for r in V:
                            a=q.AND([-E[x][r] for x in X])
                            l=-1 if a==-1 else q.new()
                            ls.append(l)
                            q.cl([-l,a])
                        q.cl(ls)
                    pending=int(game.S[X])
                    if pending:
                        for Y in product(*(game.ns[x] for x in X)):
                            caught=pending&int(trapped[Y])
                            for r in bits(caught):
                                q.cl([-starts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]+
                                     [q.AND([E[r][v]]+[-E[y][v] for y in Y]) for v in V])
                            pending&=~caught
                            if not pending:
                                break
                    assert not pending
                stats['two_turn_reject']+=1
                continue
            g=stationary(A)
            if g is not None:
                stats['stationary_reject']+=1
            else:
                stable=game.fixed()
                if all(stable[X] for X in Xs):
                    assert next(paths(A),None) is None and np.array_equal(stable,game.step(stable))
                    print('CANDIDATE adjacency',[[j for j in bits(a) if j!=i] for i,a in enumerate(A)])
                    print('unoriented P6 count 0; stable masks in CR(range(18),3) order',
                          [int(stable[X]) for X in Xs],flush=True)
                    return True
                stats['full_game_reject']+=1
            q.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in C(V,2)])
    finally:
        q.s.delete()

def run():
    start=monotonic()
    deadline=start+245
    s,copies,allc=master()
    hist=Counter()
    stats=Counter()
    first=[]
    try:
        while True:
            ok=s.solve(deadline)
            if ok is not True:
                status='EXHAUSTED' if ok is False else 'LIMIT'
                break
            M={i for i in s.s.get_model() if i>0}
            ts=tuple(t for t,ls in copies.items() for x in ls if x in M)
            if len(first)<3:
                first.append(ts)
            hist[len(ts),sum(W[t] for t in ts)]+=1
            result=completion(ts,deadline,stats)
            if result is not False:
                status='CANDIDATE' if result is True else 'LIMIT'
                break
            s.cl([-x if x in M else x for x in allc])
        print('degree 5 last core, n=18:',status,'core degree capacities',cap,'ordered core folds',fold)
        print('first-layer profiles by (layer size, BFS weight)',dict(sorted(hist.items())),
              'sample profiles as neighborhood masks',first)
        print('exact completion results',dict(stats),'seconds',round(monotonic()-start,2),flush=True)
    finally:
        s.s.delete()
run()
```
