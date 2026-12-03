```python
from itertools import combinations as C, combinations_with_replacement as CR, permutations, product, islice
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def comps(A,m):
    while m:
        f = seen = m & -m
        while f:
            a = 0
            for x in bits(f):
                a |= A[x]
            f = a & m & ~seen
            seen |= f
        yield seen
        m ^= seen

def paths(A):
    def dfs(p,m):
        u = p[-1]
        if len(p)==6:
            if p[0]<u:
                yield p
        else:
            for v in bits(m & A[u]):
                yield from dfs(p+(v,),m & ~A[u] & ~(1<<v))
    for u in range(len(A)):
        yield from dfs((u,),((1<<len(A))-1) ^ (1<<u))

def ring(i,j,h):
    return (i-j)%h in (1,h-1)

@lru_cache(None)
def templates(h,t):
    out=set()
    for p in permutations(range(h+t),6):
        if p[0]>p[-1] or any(j not in p for j in range(h,h+t)):
            continue
        terms=[]
        for i,j in C(range(6),2):
            a,b=sorted((p[i],p[j]))
            if b<h:
                if ring(a,b,h)!=(j==i+1):
                    break
            else:
                terms.append((a,b,-1 if j==i+1 else 1))
        else:
            out.add(tuple(sorted(terms)))
    return sorted(out)

class Game:
    def __init__(self,A,k):
        self.A=A
        n=self.n=len(A)
        assert 0<n<=32
        self.k=k
        self.full=(1<<n)-1
        self.ns=[list(bits(m)) for m in A]
        self.tabs=[]
        for i in range(0,n,8):
            t=[0]*256
            for b in range(1,256):
                j=i+(b & -b).bit_length()-1
                t[b]=t[b&(b-1)] | (A[j] if j<n else 0)
            self.tabs.append(np.array(t,dtype=np.uint32))
        self.S=np.full((n,)*k,self.full,dtype=np.uint32)
        d=np.array([self.full^m for m in A],dtype=np.uint32)
        for ax in range(k):
            shape=[1]*k
            shape[ax]=n
            self.S &= d.reshape(shape)
    def dil(self,s):
        z=np.zeros_like(s)
        for off,tab in enumerate(self.tabs):
            z |= tab[(s>>(8*off))&255]
        return z
    def step(self,s):
        t=self.dil(s)
        for ax in range(self.k):
            a=np.moveaxis(t,ax,0)
            t=np.moveaxis(np.stack([np.bitwise_and.reduce(a[ns],axis=0)
                                    for ns in self.ns]),0,ax)
        return self.S & t
    def fixed(self):
        s=self.S
        counts=[]
        while True:
            counts.append(int(np.count_nonzero(s)))
            t=self.step(s)
            if np.array_equal(s,t):
                return s,counts
            assert np.all((s&t)==t)
            s=t

def dismantles(A,m):
    while m.bit_count()>1:
        for u in bits(m):
            if any(not (m&A[u]&~A[v]) for v in bits(m&A[u]&~(1<<u))):
                m ^= 1<<u
                break
        else:
            return False
    return True

def guards(A):
    V=range(len(A))
    allv=(1<<len(A))-1
    @lru_cache(None)
    def one(m):
        return dismantles(A,m)
    @lru_cache(None)
    def two(m):
        vs=list(bits(m))
        B=[sum(1<<i for i,v in enumerate(vs) if A[u]>>v&1) for u in vs]
        return bool(np.any(Game(B,2).fixed()[0]==0))
    for u,v in C(V,2):
        if all(one(m) for m in comps(A,allv & ~(A[u]|A[v]))):
            return (u,v)
    for u in V:
        if all(two(m) for m in comps(A,allv ^ A[u])):
            return (u,)
    return None

class Search:
    def __init__(self,n,h):
        self.n=n
        self.V=V=range(n)
        self.full=(1<<n)-1
        self.top=1
        self.s=Minisat22(bootstrap_with=[[1]])
        self.E=E=[[1]*n for _ in V]
        self.ands={}
        self.starts={}
        self.X=list(CR(V,3))
        self.stats=Counter()
        B=range(6,6+h)
        for i,j in C(V,2):
            if j<6:
                e=1 if ring(i,j,6) else -1
            elif i in B and j in B:
                e=1 if ring(i,j,h) else -1
            elif j in B and i in (0,3):
                e=-1
            else:
                e=self.new()
            E[i][j]=E[j][i]=e
        # The second hole is forced somewhere outside N[0] U N[3]:
        # if all components there are chordal, guards 0,3 plus one cop win.
        for u in range(6+h,n-1):
            self.lex((E[w][u],E[w][u+1]) for w in V if w not in (u,u+1))
        for shift,sign,b,d in product((0,3),(-1,1),range(h),(-1,1)):
            self.lex((E[i][6+j],E[(shift+sign*i)%6][6+(b+d*j)%h])
                     for j in range(h) for i in (1,2,4,5))
        for u,v in permutations(V,2):
            self.cl([self.AND(E[u][w],-E[v][w]) for w in V if w not in (u,v)])
        # Every stationary pair must leave >=4 vertices: components on
        # at most three vertices are all dismantlable.
        for u,v in C(V,2):
            opts=[self.AND(-E[u][w],-E[v][w]) for w in V if w not in (u,v)]
            k=4-opts.count(1)
            ls=[l for l in opts if abs(l)!=1]
            if k<=0:
                continue
            if len(ls)<k:
                self.cl([])
            else:
                enc=CardEnc.atleast(lits=ls,bound=k,top_id=self.top,
                                    encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.s.append_formula(enc.clauses)
        for cyc in (tuple(range(6)),tuple(B)):
            ext=[x for x in V if x not in cyc]
            for t in (1,2):
                pat=templates(len(cyc),t)
                for vs in C(ext,t):
                    mp=cyc+vs
                    for terms in pat:
                        self.cl([sg*E[mp[a]][mp[b]] for a,b,sg in terms])
        for X in C(range(6),3):
            self.register(X)

    def new(self):
        self.top+=1
        return self.top

    def cl(self,lits):
        q=set(lits)
        if 1 in q:
            return
        q.discard(-1)
        if not any(-l in q for l in q):
            self.s.add_clause(sorted(q,key=abs))

    def AND(self,*lits):
        q=set(lits)
        if -1 in q or any(-l in q for l in q):
            return -1
        q.discard(1)
        if len(q)<2:
            return next(iter(q),1)
        key=tuple(sorted(q))
        if key not in self.ands:
            self.ands[key]=z=self.new()
            for l in key:
                self.s.add_clause([-z,l])
        return self.ands[key]

    def lex(self,pairs):
        pre=1
        for a,b in pairs:
            if a==b:
                continue
            self.cl([-pre,a,-b])
            z=self.new()
            self.cl([-pre,-a,-b,z])
            self.cl([-pre,a,b,z])
            pre=z

    def outside(self,Y,z):
        return self.AND(*(-self.E[y][z] for y in Y))

    def register(self,X):
        if X not in self.starts:
            ls=[]
            for r in self.V:
                a=self.outside(X,r)
                if a==-1:
                    ls.append(-1)
                else:
                    z=self.new()
                    ls.append(z)
                    self.cl([-z,a])
            self.cl(ls)
            self.starts[X]=ls
        return self.starts[X]

    def movecut(self,X,r,Y):
        # If the matched moves are still legal and r is the selected
        # start, some z must be a legal robber reply outside N[Y].
        ls=[-self.starts[X][r]]+[-self.E[x][y] for x,y in zip(X,Y)]
        ls.extend(self.AND(self.E[r][z],self.outside(Y,z)) for z in self.V)
        self.cl(ls)
        self.stats['matched_move_cuts']+=1

    def run(self,secs):
        deadline=monotonic()+secs
        E=self.E
        while monotonic()<deadline:
            self.s.conf_budget(500)
            ans=self.s.solve_limited()
            if ans is None:
                self.stats['slices']+=1
                continue
            if not ans:
                return 'UNSAT'
            M=self.s.get_model()
            A=[sum(1<<j for j in self.V if (M[abs(e)-1]>0)==(e>0)) for row in E for jdummy in [0]
               for e_dummy in [0] for j_unused in []] if False else [
                sum(1<<j for j,e in enumerate(row) if (M[abs(e)-1]>0)==(e>0)) for row in E]
            self.stats['models']+=1
            cs=list(comps(A,self.full))
            if len(cs)>1:
                for m in cs:
                    self.cl([E[u][v] for u in bits(m) for v in bits(self.full^m)])
                self.stats['disconnected']+=1
                continue
            bad=list(islice(paths(A),96))
            if bad:
                for p in bad:
                    self.cl([E[p[i]][p[j]]*(-1 if j==i+1 else 1) for i,j in C(range(6),2)])
                self.stats['P6']+=1
                continue
            assert all((A[u]&~(1<<u)&~A[v])!=0 for u,v in permutations(self.V,2))
            self.stats['P6free']+=1
            g=Game(A,3)
            t=g.step(g.S)
            win=[X for X in self.X if not t[X]]
            if win:
                win.sort(key=lambda X:(int(g.S[X]).bit_count(),X not in self.starts,X))
                if g.S[win[0]]:
                    self.stats['undominated_but_two_turn']+=1
                trapped=self.full ^ g.dil(g.S)
                for X in win[:10]:
                    self.register(X)
                    pending=int(g.S[X])
                    if not pending:
                        continue
                    for Y in product(*(g.ns[x] for x in X)):
                        caught=pending & int(trapped[Y])
                        for r in bits(caught):
                            self.movecut(X,r,Y)
                        pending &= ~caught
                        if not pending:
                            break
                    assert not pending
                self.stats['two_turn_reject']+=1
                continue
            self.stats['two_turn_survive']+=1
            gg=guards(A)
            if gg is not None:
                self.stats['guard'+str(len(gg))]+=1
            else:
                z,counts=g.fixed()
                if all(z[X] for X in self.X):
                    assert next(paths(A),None) is None and np.array_equal(z,g.step(z))
                    print('CANDIDATE adjacency',[[v for v in bits(m) if v!=i] for i,m in enumerate(A)])
                    print('P6 count 0; fixed-point ordered-placement counts',counts)
                    print('safe masks in lexicographic unordered-triples-with-repeats order',
                          [int(z[X]) for X in self.X],flush=True)
                    return 'COUNTEREXAMPLE'
                self.stats['fixed_point_reject']+=1
            self.cl([(-1 if A[u]>>v&1 else 1)*E[u][v] for u,v in C(self.V,2)])
        return 'LIMIT'

def main():
    cyc=[(1<<i)|(1<<((i+1)%6))|(1<<((i-1)%6)) for i in range(6)]
    assert next(paths(cyc),None) is None
    assert not np.any(Game(cyc,1).fixed()[0]==0) and np.any(Game(cyc,2).fixed()[0]==0)
    for n,sec in [(14,5),(15,12),(16,17),(19,16),(22,18)]:
        for h in (4,5,6):
            start=monotonic()
            q=Search(n,h)
            try:
                ans=q.run(sec)
                print(n,h,ans,dict(q.stats),'openings',len(q.starts),
                      'elapsed',round(monotonic()-start,2),flush=True)
                if ans=='COUNTEREXAMPLE':
                    return
            finally:
                q.s.delete()
main()
```
