```python
from pathlib import Path

source = r'''
from itertools import combinations, combinations_with_replacement as cwr, permutations, product, islice
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cycle_edge(i,j):
    return (i-j)%6 in (1,5)

def components(A,m):
    out=[]
    while m:
        seen=front=m & -m
        while front:
            nxt=0
            for i in bits(front):
                nxt |= A[i]
            front=nxt & m & ~seen
            seen |= front
        out.append(seen)
        m &= ~seen
    return out

def paths6(A):
    def extend(p,allowed):
        if len(p)==6:
            if p[0]<p[-1]:
                yield p
            return
        last=p[-1]
        for j in bits(allowed & A[last]):
            yield from extend(p+(j,),allowed & ~A[last] & ~(1<<j))
    full=(1<<len(A))-1
    for i in range(len(A)):
        yield from extend((i,),full ^ (1<<i))

@lru_cache(None)
def templates(h):
    clauses=set()
    for p in permutations(range(6+h),6):
        if p[0]>p[-1] or any(x not in p for x in range(6,6+h)):
            continue
        terms=[]
        for i,j in combinations(range(6),2):
            a,b=sorted((p[i],p[j]))
            edge=j==i+1
            if b<6:
                if cycle_edge(a,b)!=edge:
                    break
            else:
                terms.append((a,b,-1 if edge else 1))
        else:
            clauses.add(tuple(sorted(terms)))
    return sorted(clauses)

class Game:
    def __init__(self,A,k):
        self.A=A
        n=self.n=len(A)
        self.full=(1<<n)-1
        assert n<=32
        self.k=k
        self.nei=[list(bits(m)) for m in A]
        self.tabs=[]
        for off in range(0,n,8):
            tab=[0]*256
            for x in range(1,256):
                j=(x & -x).bit_length()-1+off
                tab[x]=tab[x & (x-1)] | (A[j] if j<n else 0)
            self.tabs.append(np.array(tab,dtype=np.uint32))
        self.safe=np.full((n,)*k,self.full,dtype=np.uint32)
        for ax in range(k):
            shape=[1]*k
            shape[ax]=n
            self.safe &= np.array([self.full^m for m in A],dtype=np.uint32).reshape(shape)

    def dilate(self,s):
        d=np.zeros_like(s)
        for i,t in enumerate(self.tabs):
            d |= t[(s>>(8*i)) & 255]
        return d

    def step(self,s):
        t=self.dilate(s)
        for ax in range(self.k):
            out=np.empty_like(t)
            q=[slice(None)]*self.k
            for i,ns in enumerate(self.nei):
                q[ax]=i
                out[tuple(q)]=np.bitwise_and.reduce(t.take(ns,axis=ax),axis=ax)
            t=out
        return self.safe & t

    def fixed(self):
        s=self.safe
        sizes=[]
        while True:
            sizes.append(int(np.count_nonzero(s)))
            t=self.step(s)
            if np.array_equal(s,t):
                return s,sizes
            assert np.all((s & t)==t)
            s=t

def copwin1(A,mask):
    while mask.bit_count()>1:
        for u in bits(mask):
            if any(not (mask & A[u] & ~A[v]) for v in bits(mask & A[u] & ~(1<<u))):
                mask ^= 1<<u
                break
        else:
            return False
    return True

def guard(A):
    n=len(A)
    full=(1<<n)-1
    one={}
    two={}
    for i,j in combinations(range(n),2):
        residual=full & ~(A[i]|A[j])
        for comp in components(A,residual):
            if comp not in one:
                one[comp]=copwin1(A,comp)
            if not one[comp]:
                break
        else:
            return (i,j)
    for i in range(n):
        for comp in components(A,full ^ A[i]):
            if comp not in two:
                vs=list(bits(comp))
                B=[sum(1<<j for j,v in enumerate(vs) if A[u]>>v&1) for u in vs]
                s,_=Game(B,2).fixed()
                two[comp]=bool(np.any(s==0))
            if not two[comp]:
                break
        else:
            return (i,)
    return None

class Search:
    def __init__(self,n):
        self.n=n
        self.V=range(n)
        self.full=(1<<n)-1
        self.sol=Minisat22()
        self.sol.add_clause([1])
        self.top=1
        self.E=[[1]*n for _ in self.V]
        self.stat=Counter()
        self.starts={}
        self.X=list(cwr(self.V,3))
        for i,j in combinations(self.V,2):
            v=(1 if cycle_edge(i,j) else -1) if j<6 else self.new()
            self.E[i][j]=self.E[j][i]=v
        # A lexicographically maximal exterior labeling satisfies these comparisons.
        for u in range(6,n-1):
            v=u+1
            prefix=1
            for w in self.V:
                if w in (u,v):
                    continue
                a,b=self.E[w][u],self.E[w][v]
                self.cl([-prefix,a,-b])
                z=self.new()
                self.cl([-prefix,-a,-b,z])
                self.cl([-prefix,a,b,z])
                prefix=z
        # For each ordered u,v, some w other than u,v sees u and misses v.
        for u,v in permutations(self.V,2):
            options=[]
            for w in self.V:
                if w in (u,v):
                    continue
                a,b=self.E[u][w],-self.E[v][w]
                if -1 in (a,b):
                    continue
                if a==b==1:
                    options=[1]
                    break
                if a==1 or b==1:
                    options.append(b if a==1 else a)
                else:
                    z=self.new()
                    self.cl([-z,a])
                    self.cl([-z,b])
                    options.append(z)
            self.cl(options)
        for h in (1,2):
            for vs in combinations(range(6,n),h):
                mp=tuple(range(6))+vs
                for t in templates(h):
                    self.cl([sg*self.E[mp[a]][mp[b]] for a,b,sg in t])
        for X in combinations(range(6),3):
            self.register(X)

    def new(self):
        self.top+=1
        return self.top

    def cl(self,lits):
        q=set(lits)
        if 1 in q:
            return
        q.discard(-1)
        if any(-l in q for l in q):
            return
        self.sol.add_clause(sorted(q,key=abs))

    def register(self,X):
        if X not in self.starts:
            options=[]
            for r in self.V:
                cond={-self.E[x][r] for x in X}
                if -1 in cond:
                    options.append(-1)
                    continue
                z=self.new()
                options.append(z)
                for l in cond:
                    self.cl([-z,l])
            self.cl(options)
            self.starts[X]=options
        return self.starts[X]

    def covercut(self,X,r,Y,A):
        # If this matching remains legal and these blockers persist,
        # Y still covers N[r]. A blocker is chosen separately for each z.
        q=[-self.starts[X][r]]
        q.extend(-self.E[x][y] for x,y in zip(X,Y))
        for z in self.V:
            if z in Y:
                continue
            opts=[]
            if not (A[r]>>z&1):
                opts.append(self.E[r][z])
            opts.extend(-self.E[y][z] for y in Y if A[y]>>z&1)
            assert opts
            l=-1 if -1 in opts else min(opts,key=abs)
            q.append(l)
        self.cl(q)
        self.stat['conditional_move_cuts']+=1

    def pathcut(self,p):
        self.cl([self.E[p[i]][p[j]]*(-1 if j==i+1 else 1)
                 for i,j in combinations(range(6),2)])

    def block(self,A):
        self.cl([self.E[i][j]*(-1 if A[i]>>j&1 else 1)
                 for i,j in combinations(self.V,2) if j>=6])

    def run(self,seconds):
        end=monotonic()+seconds
        s=self.sol
        while monotonic()<end:
            s.conf_budget(600)
            ok=s.solve_limited()
            if ok is None:
                self.stat['budget_slices']+=1
                continue
            if not ok:
                return 'UNSAT'
            model=s.get_model()
            def val(l):
                return (model[abs(l)-1]>0)==(l>0)
            A=[sum(1<<j for j in self.V if val(self.E[i][j])) for i in self.V]
            self.stat['SAT_models']+=1
            comps=components(A,self.full)
            if len(comps)>1:
                for c in comps:
                    self.cl([self.E[u][v] for u in bits(c) for v in bits(self.full^c)])
                self.stat['disconnected']+=1
                continue
            bad=list(islice(paths6(A),96))
            if bad:
                for p in bad:
                    self.pathcut(p)
                self.stat['with_P6']+=1
                continue
            self.stat['connected_P6free']+=1
            game=Game(A,3)
            after=game.step(game.safe)
            win=[X for X in self.X if after[X]==0]
            if win:
                win.sort(key=lambda X:(int(game.safe[X]).bit_count(),X not in self.starts,X))
                trapped=game.full ^ game.dilate(game.safe)
                for X in win[:10]:
                    self.register(X)
                    pending=int(game.safe[X])
                    if not pending:
                        self.stat['dominating_opening_cuts']+=1
                        continue
                    for Y in product(*(game.nei[x] for x in X)):
                        caught=pending & int(trapped[Y])
                        for r in bits(caught):
                            self.covercut(X,r,Y,A)
                        pending &= ~caught
                        if not pending:
                            break
                    assert not pending
                self.stat['two_turn_rejections']+=1
                if all(int(game.safe[X]) for X in self.X):
                    self.stat['no_dominating_triple']+=1
                continue
            self.stat['two_turn_survivors']+=1
            g=guard(A)
            if g is not None:
                self.stat['stationary_'+str(len(g))]+=1
                self.block(A)
                continue
            stable,sizes=game.fixed()
            if any(stable[X]==0 for X in self.X):
                self.stat['unrestricted_rejections']+=1
                self.block(A)
                continue
            assert all(stable[X]!=0 for X in self.X)
            assert np.array_equal(stable,game.step(stable))
            assert next(paths6(A),None) is None
            print('CANDIDATE adjacency',[[j for j in bits(A[i]) if j!=i] for i in self.V],flush=True)
            print('P6 count 0; fixed-point trajectory (ordered placements)',sizes,flush=True)
            print('safe masks, lexicographic combinations_with_replacement order',
                  [int(stable[X]) for X in self.X],flush=True)
            return 'COUNTEREXAMPLE'
        return 'TIME_LIMIT'

def batch(schedule):
    for n,sec in schedule:
        t=monotonic()
        q=Search(n)
        try:
            status=q.run(sec)
            print('n',n,status,dict(q.stat),'registered',len(q.starts),
                  'seconds',round(monotonic()-t,2),flush=True)
            if status=='COUNTEREXAMPLE':
                break
        finally:
            q.sol.delete()
'''
path=Path("hex6_cegis_v1.py")
if not path.exists():
    with path.open("x") as f:
        f.write(source)
else:
    assert path.read_text()==source
exec(compile(source,str(path),"exec"))
C=[(1<<i)|(1<<((i+1)%6))|(1<<((i-1)%6)) for i in range(6)]
assert next(paths6(C),None) is None
assert next(paths6([m & ~(1<<(5-i)) if i in (0,5) else m for i,m in enumerate(C)]))==(0,1,2,3,4,5)
assert not np.any(Game(C,1).fixed()[0]==0) and np.any(Game(C,2).fixed()[0]==0)
print("cycle-compatible P6 clause templates, one/two exterior vertices:",len(templates(1)),len(templates(2)),flush=True)
batch([(6,2),(7,2),(8,3),(9,4),(10,6),(11,9),(12,12),(13,15),(15,22),(19,38),(22,42)])
```
