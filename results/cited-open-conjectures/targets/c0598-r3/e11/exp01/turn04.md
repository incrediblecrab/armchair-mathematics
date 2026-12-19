```python
from itertools import combinations
import numpy as np
from collections import Counter
from time import monotonic
from tempfile import NamedTemporaryFile

mod = r'''
from itertools import combinations
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from time import monotonic

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

def game(G,k):
    n=len(G)
    H=[a|1<<i for i,a in enumerate(G)]
    adj=[list(bits(m)) for m in H]
    allv=(1<<n)-1
    safe=np.full((n,)*k,allv,dtype=np.uint32)
    for i in range(k):
        shp=[1]*k
        shp[i]=n
        safe &= np.array([allv^m for m in H],dtype=np.uint32).reshape(shp)
    tabs=[]
    for i in range(0,n,8):
        tab=[0]*256
        for m in range(1,256):
            j=i+(m&-m).bit_length()-1
            tab[m]=tab[m&(m-1)] | (H[j] if j<n else 0)
        tabs.append(np.array(tab,dtype=np.uint32))
    T=safe.copy()
    rounds=0
    while T.all():
        U=np.zeros_like(T)
        for i,tab in enumerate(tabs):
            U |= tab[(T>>(8*i))&255]
        for axis in range(k):
            V=np.moveaxis(U,axis,0)
            U=np.moveaxis(np.stack([np.bitwise_and.reduce(V[L],axis=0)
                                    for L in adj]),0,axis)
        U &= T
        rounds+=1
        if np.array_equal(U,T):
            return False,rounds,int(sum(int(x).bit_count() for x in T.flat))
        T=U
    return True,rounds,tuple(map(int,np.argwhere(T==0)[0]))

def paths(G,k,mask=None):
    if mask is None:
        mask=(1<<len(G))-1
    def dfs(v,allow,q):
        opts=G[v]&allow
        if len(q)==k-1:
            for w in bits(opts):
                if q[0]<w:
                    yield q+(w,)
        else:
            for w in bits(opts):
                yield from dfs(w,allow&~G[v],q+(w,))
    for v in bits(mask):
        yield from dfs(v,mask^(1<<v),(v,))

def component(G,v,A):
    f=c=1<<v
    while f:
        m=0
        for j in bits(f):
            m|=G[j]
        f=m&A&~c
        c|=f
    return c

class CNF:
    def __init__(self):
        self.pool=IDPool()
        self.sol=Solver(name="g4")
        self.true=self.pool.id()
        self.sol.add_clause([self.true])
        self.ands={}
    def add(self,L):
        t=self.true
        L=set(L)
        if t in L or any(-u in L for u in L):
            return
        L.discard(-t)
        self.sol.add_clause(sorted(L,key=abs))
    def var(self):
        return self.pool.id()
    def conj(self,L):
        t=self.true
        L=frozenset(v for v in L if v!=t)
        if -t in L or any(-v in L for v in L):return -t
        if not L:return t
        if len(L)==1:return next(iter(L))
        if L not in self.ands:
            v=self.var()
            self.ands[L]=v
            for u in L:self.add([-v,u])
            self.add([v,*(-u for u in L)])
        return self.ands[L]
    def bound(self,L,k,guard=None):
        t=self.true
        k-=L.count(t)
        L=[v for v in L if abs(v)!=t]
        tail=[] if guard is None else [-guard]
        if k>=len(L):return
        if k<0:self.add(tail);return
        if k==0:
            for v in L:self.add([-v]+tail)
            return
        for cl in CardEnc.atmost(L,bound=k,vpool=self.pool,encoding=EncType.seqcounter).clauses:
            self.add(cl+tail)
    def atleast(self,L,k,guard=None):
        self.bound([-v for v in L],len(L)-k,guard)
    def lex(self,A,B):
        eq=self.true
        for a,b in zip(A,B):
            if a==b:continue
            self.add([-eq,a,-b])
            same=-self.conj([-self.conj([a,b]),-self.conj([-a,-b])])
            eq=self.conj([eq,same])

@lru_cache(None)
def forests(n):
    if n==0:return ((),)
    return tuple((t,)+r for k in range(1,n+1) for ch in forests(k-1)
                 for t in [(k,ch)] for r in forests(n-k) if not r or t<=r[0])
def core(f):
    A=[]
    def visit(t,m):
        i=len(A)
        A.append(m)
        for u in t[1]:visit(u,m|1<<i)
    for t in f:visit(t,0)
    return tuple(sum(1<<j for j in range(len(A))
                 if j!=i and not ((A[i]>>j|A[j]>>i)&1)) for i in range(len(A)))
def row(s,pairs,m):
    a=[0]*s
    for i,(u,v) in enumerate(pairs):
        if (m>>i)&1:
            a[u]|=1<<v
            a[v]|=1<<u
    return tuple(a)
def paired(p,b):
    s=len(p)
    return (tuple(a|1<<(s+i) for i,a in enumerate(p))+
            tuple((a<<s)|1<<i|1<<(2*s) for i,a in enumerate(b))+
            ((((1<<s)-1)<<s),))
pair4=list(combinations(range(4),2))
@lru_cache(None)
def rule(m):
    p=row(4,pair4,m)
    out=None
    for z in range(64):
        if next(paths(paired(p,row(4,pair4,z)),6),None) is None:
            out=z if out is None else out&z
    return out
def lower(p):
    b=[0]*len(p)
    for I in combinations(range(len(p)),4):
        m=sum(((p[I[i]]>>I[j])&1)<<k for k,(i,j) in enumerate(pair4))
        v=rule(m)
        if v is None:return
        for k in bits(v):
            i,j=(I[x] for x in pair4[k])
            b[i]|=1<<j
            b[j]|=1<<i
    return tuple(b)
def group(cap,d,s):
    L=[]
    for f in forests(s):
        p=core(f)
        b=lower(p)
        if b is None:continue
        rem=[cap-2-m.bit_count() for m in b]
        if min(rem)>=1 and sum(rem)>=23-d-s and all(m.bit_count()<cap for m in p):
            L.append((p,b))
    return sorted(L,key=lambda t:(-sum(m.bit_count() for m in t[0]),
                                  -sum(m.bit_count() for m in t[1]),t[0]))

# Choose a smallest connected induced Q in R with cop number > 2.
# This Q exists whenever h parked plus two roamers cannot win. Its
# necessity does NOT depend on any previous order-23 counterexample census.
# If some component K of Q-N[x] is dominated by y (closed neighborhood),
# project K to x. Q-K is smaller and connected; two cops win there.
# A capture of the projected robber at x parks that cop while the other
# walks to y and catches the actual robber confined to K.
# Likewise no u can be projected to v if N(u)-{v} is contained in N(v).
def search(cap,d,p,b,seconds):
    clk=monotonic()
    cn=CNF()
    t=cn.true
    s=len(p)
    nr=23-d
    # Out-of-Q vertices remain present, but unselected leaves may be
    # omitted in this relaxation (they cannot destroy any induced P6).
    R=list(range(nr)); P=R[:s]; X=R[s:]
    B=list(range(nr,nr+s)); h=nr+s; n=h+1
    E=[[-t]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        if j==h:v=t if i in B else -t
        elif i in P and j in P:v=t if p[i]>>j&1 else -t
        elif i in P and j in B:v=t if i==j-nr else -t
        elif i in B and j in B and b[i-nr]>>(j-nr)&1:v=t
        else:v=cn.var()
        E[i][j]=E[j][i]=v
    for i in range(h):cn.bound(E[i],cap)
    for x in X:cn.add([E[x][u] for u in B])
    for i,u in enumerate(B):
        cn.add([cn.conj([E[u][x],E[u][y],-E[x][y]])
                for x,y in combinations([i]+X,2)])
    q=[cn.var() for i in R]
    cn.atleast(q,10)
    # Twin classes of the marked representative graph act on matched pairs.
    for i,j in combinations(P,2):
        if not (p[i]^p[j]) & ~((1<<i)|(1<<j)):
            cn.add([q[i],-q[j]])
    for i,j in zip(X,X[1:]):
        cn.lex([q[i]]+[E[i][u] for u in B+P],[q[j]]+[E[j][u] for u in B+P])
    for x in R:
        for y in R:
            if x!=y:
                cn.add([-q[x],-q[y]]+[cn.conj([q[z],E[x][z],-E[y][z]])
                                       for z in R if z not in (x,y)])
    # In Q, all initial pairs have a safe robber placement.
    for x,y in combinations(R,2):
        cn.add([-q[x],-q[y]]+[cn.conj([q[z],-E[x][z],-E[y][z]])
                               for z in R if z not in (x,y)])
    # Against stationary x in Q there must be a nonchordal component.
    # An induced cycle has order 4..6. Encode the degree-2 set; forbid
    # triangles lazily, so the set cannot be two disjoint triangles.
    W=[]
    for x in R:
        vs=[z for z in R if x!=z and E[x][z]!=t]
        m={z:cn.var() for z in vs}
        W.append(m)
        cn.atleast(list(m.values()),4,q[x]);cn.bound(list(m.values()),6)
        for z,v in m.items():
            cn.add([-v,q[x]]);cn.add([-v,q[z]]);cn.add([-v,-E[x][z]])
            deg=[cn.conj([m[y],E[z][y]]) for y in vs if z!=y]
            cn.atleast(deg,2,v);cn.bound(deg,2,v)
    stat=Counter();status="TIME";witness=None
    while monotonic()<clk+seconds:
        cn.sol.conf_budget(600)
        res=cn.sol.solve_limited()
        if res is None:continue
        if not res:status="UNSAT";break
        pos=set(v for v in cn.sol.get_model() if v>0)
        def val(v):return (abs(v) in pos)==(v>0)
        G=[sum(1<<j for j in range(n) if val(E[i][j])) for i in range(n)]
        Q=sum(1<<x for x in R if val(q[x]))
        changed=False
        stat['models']+=1
        for m in W:
            V=[z for z,u in m.items() if u in pos]
            for a,c,e in combinations(V,3):
                if G[a]>>c&1 and G[a]>>e&1 and G[c]>>e&1:
                    cn.add([-m[a],-m[c],-m[e],-E[a][c],-E[a][e],-E[c][e]])
                    changed=True;stat['tri']+=1
        # A dominated component in Q-N[x] cannot persist. Learn a
        # certificate valid even when Q changes: keep x,y in Q, keep
        # all K in Q and outside N[x], y dominates K, and no new exit.
        # K may even become disconnected: every resulting component is
        # still dominated. Changes inside K need not occur in the clause.
        for x in bits(Q):
            outer=Q&~(G[x]|1<<x)
            todo=outer
            while todo:
                K=component(G,(todo&-todo).bit_length()-1,outer)
                todo&=~K
                Y=[y for y in bits(Q) if not K&~(G[y]|1<<y)]
                if not Y:continue
                cl=[-q[x]]+[-q[z] for z in bits(K)]+[E[x][z] for z in bits(K)]
                for v in R:
                    if v==x or K>>v&1:continue
                    touches=-cn.conj([-E[v][z] for z in bits(K)])
                    cl.append(cn.conj([q[v],-E[v][x],touches]))
                for y in Y:
                    cn.add(cl+[-q[y]]+[-E[y][z] for z in bits(K) if z!=y])
                    stat['component']+=1
                changed=True
        clauses=set()
        for a in paths(G,6):
            cl=frozenset(v for i,j in combinations(range(6),2)
                         for v in [(-1 if j==i+1 else 1)*E[a[i]][a[j]]]
                         if v!=-t)
            clauses.add(cl)
        if clauses:
            for cl in sorted(clauses,key=lambda v:(len(v),tuple(sorted(v))))[:1200]:
                cn.add(cl);stat['P6']+=1
            changed=True
        if changed:continue
        V=list(bits(Q))
        A=[sum(((G[u]>>v)&1)<<i for i,v in enumerate(V)) for u in V]
        win,_,_=game(A,2)
        if not win:
            status="RESISTANT_Q";witness=(tuple(G),Q);break
        # No induced Q with this particular labeled graph is minimum resistant.
        cn.add([-q[u] for u in V]+[q[v] for v in R if v not in V]+
               [-E[u][v] if G[u]>>v&1 else E[u][v] for u,v in combinations(V,2)])
        stat['game']+=1
    cn.sol.delete()
    return status,dict(stat),witness
'''
with NamedTemporaryFile(mode="w",suffix=".py",prefix="representative_core_",dir=".",delete=False) as f:
    f.write(mod)
    print("reusable module",f.name,flush=True)
exec(mod)

examples=[
(393472,512,1024,6293504,4096,8384,16544,32864,1040385,1171458,1171460,14802952,1171472,1122080,1122112,1122176,65280,524545,524545,393472,8390664,8390664,6293504),
(196736,256,3146240,1024,2048,8392704,8192,508417,544770,7357572,49672,544784,8931616,540736,16256,1152,262273,262273,196736,14592,4194820,4194820,3146240,4128),
(9175296,786944,7341304,7342324,7344364,6299868,5259452,3178620,261121,261122,9241348,9241352,9241360,10322720,11338560,13443968,8453888,9175808,195587,195587,6299868,5259452,3178620,261121),
(1573120,1704448,14681336,14682356,12587244,14688476,10502332,6324348,261121,392194,1770244,1786632,3867408,1770272,5965632,10158976,65280,326914,1704448,326659,326659,12587244,10502332,6324348),
(786688,512,1024,6293744,7344360,7348440,5259448,3178616,260097,915458,915460,10290952,9242384,9242400,11339584,13436800,8453888,786688,196097,196097,6293744,5259448,3178616,129024),
(524544,655872,132096,14682352,14684392,12591320,10502328,6324344,261121,391170,653572,1775368,1773328,3868448,5965632,10160000,65280,325894,655872,326659,63488,12591320,10502328,6324344),
(256,512,787456,2048,6295776,4202704,6308016,2130032,258049,260098,1961988,258568,200464,2314016,208704,4394880,8453888,64256,1049604,1049604,787456,4202704,2130032,65536),
(256,512,1573888,2048,12587232,8397008,12599472,4227184,520193,258050,3796996,520200,241424,4284192,241472,8478592,65280,23296,2304,2098180,2098180,1573888,8397008,4227184),
(393472,512,1024,2048,4096,8384,16544,32864,1040385,15851522,15851524,15851528,15851536,3219232,3219264,3219328,65280,524545,524545,393472,12647936,12647936,3153408,3153408),
(256,512,787456,2048,4096,8192,12599424,10649664,246785,260098,2081028,250376,248336,246304,2178880,4276096,8453888,4210560,1049604,1049604,787456,12599424,10649664,6357184),
(256,512,1024,3934208,4096,8192,8405120,4227136,247297,259330,250628,4046856,247312,246304,4276032,8470400,65280,14080,2623496,1312776,2623496,1312776,8405120,4227136)]
examples[0]=examples[0][:20]+(62976,)+examples[0][20:]
for i,G in enumerate(examples):
    assert len(G)==24 and all(((G[u]>>v)^(G[v]>>u))&1==0 for u,v in combinations(range(24),2))
    ans=[]
    for k in (1,2,3):
        ans.append(game(G,k))
        if ans[-1][0]:break
    print("previous completion",i,"P5,P6 sets",*[sum(1 for _ in paths(G,k)) for k in (5,6)],
          "cop number",k if ans[-1][0] else ">3","kernel runs",ans,flush=True)
end=monotonic()+253
for cap,d,s,inds in [(9,9,9,[3,5]),(8,8,8,[3,4]),(7,7,7,[3]),
                      (9,9,8,[0,7,10,13,14,15,16]),(9,8,8,[0,7,10,13,14,15,16])]:
    L=group(cap,d,s)
    for i in inds:
        if monotonic()>end:break
        p,b=L[i]
        sec=25 if cap==s else 9
        print("reduced Q", (cap,d,s),i,search(cap,d,p,b,min(sec,end-monotonic())),flush=True)
```
