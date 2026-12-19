```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22
from pysat.card import CardEnc, EncType

# Stationary-guard preprocessing for the unrestricted C6 search:
# classify the small components H that could actually defeat the two
# mobile cops in G-N[g]. No fold restriction is imposed inside H.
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

def p6(A):
    def dfs(p,m):
        u=p[-1]
        if len(p)==6:
            if p[0]<u:
                yield p
            return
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

def fixed2(A):
    n=len(A)
    full=(1<<n)-1
    X=list(combinations_with_replacement(range(n),2))
    nbr=[list(bits(m)) for m in A]
    S={x:full&~(A[x[0]]|A[x[1]]) for x in X}
    init=S.copy()
    moves={x:{tuple(sorted(y)) for y in product(nbr[x[0]],nbr[x[1]])} for x in X}
    while True:
        @lru_cache(None)
        def dil(m):
            a=0
            for v in bits(m):
                a|=A[v]
            return a
        D={x:dil(s) for x,s in S.items()}
        T={}
        for x in X:
            a=init[x]
            for y in moves[x]:
                a&=D[y]
                if not a:
                    break
            T[x]=a
        if T==S:
            return T
        S=T

class Case:
    def __init__(self,n,d,h):
        self.n=n
        self.V=V=range(n)
        self.full=(1<<n)-1
        self.s=Minisat22(bootstrap_with=[[1]])
        self.top=1
        self.E=E=[[1]*n for _ in V]
        self.stats=Counter()
        self.seenstarts={}
        self.conjs={}
        # Fix a maximum-degree vertex 0, its d neighbors L, and a
        # hole B in the remainder. Such a hole is necessary: otherwise
        # the stationary cop at 0 leaves only chordal components.
        L=range(1,d+1)
        B=range(d+1,d+h+1)
        R=range(d+h+1,n)
        for u,v in combinations(V,2):
            if u==0:
                e=1 if v in L else -1
            elif u in B and v in B:
                e=1 if (v-u)%h in (1,h-1) else -1
            else:
                self.top+=1
                e=self.top
            E[u][v]=E[v][u]=e

        def lex(pairs):
            pre=1
            for a,b in pairs:
                if a==b:
                    continue
                self.cl([-pre,a,-b])
                self.top+=1
                self.cl([-pre,-a,-b,self.top])
                self.cl([-pre,a,b,self.top])
                pre=self.top

        # All comparisons are against relabelings of the same edge
        # word. A single lex-maximal labeling satisfies them jointly.
        pairs=list(combinations(V,2))
        def compare(p):
            lex((E[u][v],E[p[u]][p[v]]) for u,v in pairs)
        for block in (L,R):
            for u,v in zip(block,block[1:]):
                p=list(V)
                p[u],p[v]=v,u
                compare(p)
        for b,sg in product(range(h),(-1,1)):
            p=list(V)
            for i in range(h):
                p[B[i]]=B[(b+sg*i)%h]
            compare(p)
        for u in V:
            ls=[E[u][w] for w in V if w!=u]
            bound=d-ls.count(1)
            ls=[l for l in ls if abs(l)!=1]
            if bound<0:
                self.cl([])
            elif bound<len(ls):
                enc=CardEnc.atmost(lits=ls,bound=bound,top_id=self.top,
                                   encoding=EncType.seqcounter)
                self.top=max(self.top,enc.nv)
                self.s.append_formula(enc.clauses)

    def cl(self,ls):
        a=set(ls)
        if 1 in a or any(-l in a for l in a):
            return
        a.discard(-1)
        self.s.add_clause(sorted(a,key=abs))

    def conj(self,ls):
        a=set(ls)
        if -1 in a or any(-l in a for l in a):
            return -1
        a.discard(1)
        if len(a)<=1:
            return next(iter(a),1)
        key=tuple(sorted(a))
        if key not in self.conjs:
            self.top+=1
            self.conjs[key]=self.top
            for l in a:
                self.cl([-self.top,l])
        return self.conjs[key]

    def two_turn(self,A):
        E=self.E
        V=self.V
        full=self.full
        ranked=sorted(combinations_with_replacement(V,2),
                      key=lambda x:(A[x[0]]|A[x[1]]).bit_count(),reverse=True)
        for X in ranked:
            pending=full&~(A[X[0]]|A[X[1]])
            traps=[]
            for Y in product(*(bits(A[x]) for x in X)):
                if not pending:
                    break
                safe=full&~(A[Y[0]]|A[Y[1]])
                for r in list(bits(pending)):
                    if not (safe&A[r]):
                        traps.append((r,Y))
                        pending^=1<<r
            if pending:
                continue
            if X not in self.seenstarts:
                starts=[]
                for r in V:
                    a=self.conj([-E[x][r] for x in X])
                    if a==-1:
                        starts.append(-1)
                    else:
                        self.top+=1
                        starts.append(self.top)
                        self.cl([-self.top,a])
                self.cl(starts)
                self.seenstarts[X]=starts
            for r,Y in traps:
                ls=[-self.seenstarts[X][r]]+[-E[x][y] for x,y in zip(X,Y)]
                for z in V:
                    ls.append(self.conj([E[r][z]]+[-E[y][z] for y in Y]))
                self.cl(ls)
            return True
        return False

    def run(self,secs,keep):
        E=self.E
        V=self.V
        deadline=monotonic()+secs
        while monotonic()<deadline:
            self.s.conf_budget(500)
            ans=self.s.solve_limited()
            if ans is None:
                continue
            if not ans:
                return 'exhausted'
            M=self.s.get_model()
            A=[sum(1<<j for j,e in enumerate(row) if (M[abs(e)-1]>0)==(e>0))
               for row in E]
            cs=list(components(A,self.full))
            if len(cs)>1:
                for m in cs:
                    self.cl([E[u][v] for u in bits(m) for v in bits(self.full^m)])
                self.stats['disconnected']+=1
                continue
            bad=list(islice(p6(A),60))
            if bad:
                for p in bad:
                    self.cl([(-1 if j==i+1 else 1)*E[p[i]][p[j]]
                             for i,j in combinations(range(6),2)])
                self.stats['P6']+=1
                continue
            cuts=0
            for u in V:
                rem=self.full^A[u]
                if not chordal(A,rem):
                    continue
                # A subset of a chordal residual is still chordal.
                self.cl([-E[u][v] for v in bits(A[u]) if u!=v]+
                        [E[v][w]*(-1 if A[v]>>w&1 else 1)
                         for v,w in combinations(bits(rem),2)])
                cuts+=1
            if cuts:
                self.stats['chordal_guard']+=1
                continue
            if self.two_turn(A):
                self.stats['two_turn']+=1
                continue
            T=fixed2(A)
            if all(T.values()):
                G=nx.Graph()
                G.add_nodes_from(V)
                G.add_edges_from((u,v) for u,v in combinations(V,2) if A[u]>>v&1)
                if not any(nx.is_isomorphic(G,F) for F in keep):
                    keep.append(G)
                    print('new hard residual',self.n,'edges',sorted(G.edges()),
                          'two-cop stable opening counts',
                          dict(sorted(Counter(m.bit_count() for m in T.values()).items())),
                          flush=True)
                self.stats['two_cop_evasion']+=1
            else:
                self.stats['eventual_capture']+=1
            self.cl([E[u][v]*(-1 if A[u]>>v&1 else 1) for u,v in combinations(V,2)])
        return 'limit'

def entrances(G):
    # For H a hard residual, g is anticomplete to H. Some neighbor w
    # of g sees H, as the full graph is connected. Test every nonempty
    # type T=N(w) intersect H on H plus the edge gw.
    n=len(G)
    A=[(1<<v)|sum(1<<u for u in G[v]) for v in range(n)]
    hist=Counter()
    for t in range(1,1<<n):
        B=[row|(((t>>v)&1)<<n) for v,row in enumerate(A)]
        B.extend([t|(3<<n),3<<n])
        if next(p6(B),None) is None:
            hist[t.bit_count()]+=1
    return dict(sorted(hist.items()))

begin=monotonic()
for n,casecap in [(8,2),(9,4),(10,9),(11,12)]:
    winners=[]
    total=Counter()
    statuses=[]
    # Maximum degree <=2 gives a path or cycle and two cops suffice.
    # Maximum degree > n-5 leaves at most three vertices for the
    # mobile cop, with a stationary guard at a max-degree vertex.
    for d in range(3,n-4):
        for h in range(4,min(6,n-1-d)+1):
            q=Case(n,d,h)
            try:
                status=q.run(casecap,winners)
                statuses.append((d,h,status))
                total.update(q.stats)
            finally:
                q.s.delete()
    print('order',n,'cases',statuses,'stats',dict(total),
          'hard residual isomorphism classes found',len(winners),flush=True)
    for G in winners[:4]:
        print('admissible nonempty entrance types by size',entrances(G),flush=True)
print('elapsed',round(monotonic()-begin,2))
```
