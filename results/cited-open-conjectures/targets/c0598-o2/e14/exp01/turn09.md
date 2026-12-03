```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

def bits(m):
    while m:
        h=m&-m; yield h.bit_length()-1; m^=h

def extend(A,t):
    n=len(A)
    return tuple(m|((t>>j&1)<<n) for j,m in enumerate(A))+(t,)

def paths6(A):
    def dfs(z,p,ban):
        if len(p)==6:
            if p[0]<z:yield p
        else:
            for q in bits(A[z]&~ban):
                yield from dfs(q,p+(q,),ban|A[z]|(1<<q))
    for q in range(len(A)):yield from dfs(q,(q,),1<<q)

def scaffold(e):
    A=[0]*8
    for i,j in [(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),
                (3,4),(3,5),(3,6),(3,7)]+[
                    p for h,p in enumerate([(5,6),(5,7),(6,7)]) if e>>h&1]:
        A[i]|=1<<j; A[j]|=1<<i
    return tuple(A)

def cls(t):
    if not t&8:return 'O'
    if t&1:return 'Y'
    if t&2:return 'J'
    if t&4:return 'B'
    return 'U'

class Trace:
    def __init__(self,e):
        self.A=A=scaffold(e); self.C=C=[m|1<<j for j,m in enumerate(A)]
        self.top=IDPool(start_from=2); self.sol=Solver(name="g4");self.sol.add_clause([1])
        self.ands={};self.ors={};self.st={};self.safe={};self.reqs={}
        T=[t for t in range(1,256) if (cls(t)!='U' or t&48==48)
           and next(paths6(extend(A,t)),None) is None]
        self.T=T; self.order=list(range(8))+[8+t for t in T]
        self.V=V={t:self.new() for t in T}
        self.M=B={t:self.new() for t in T}
        for t in T:self.cl(-B[t],V[t])
        self.edges={};self.may=set();self.forced=set()
        caps={t:[] for t in T}; self.zero={}
        for t in T:
            H=extend(A,t)
            self.zero[t]=next(paths6(extend(H,256)),None) is None
            for u in T:
                if u<t:continue
                noedge=({cls(t),cls(u)}!={'B','U'} and next(paths6(extend(H,u)),None) is None)
                edge=next(paths6(extend(H,u|256)),None) is None
                if t==u:
                    if not(noedge or edge):self.cl(-B[t])
                    continue
                key=t,u
                if edge:self.may.add(key)
                if not noedge and not edge:
                    self.cl(-V[t],-V[u]);continue
                if not edge:continue
                if not noedge:
                    self.forced.add(key); l=self.And((V[t],V[u]))
                    caps[t].append(B[u]);caps[u].append(B[t])
                else:
                    l=self.new();self.cl(-l,V[t]);self.cl(-l,V[u])
                self.edges[key]=l
                caps[t].append(l);caps[u].append(l)
        for t in T:self.cap(caps[t],11-t.bit_count(),V[t])
        for z,a in enumerate(A):
            self.cap([l for t in T if t>>z&1 for l in (V[t],B[t])],11-a.bit_count())
        self.gates={}
        for c in "BJYU":
            lits=[l for t in T if cls(t)==c for l in (V[t],B[t])]
            for k in range(9):
                g=self.new();self.cap(lits,k,g);self.gates[c,k]=g
        self.D=list(cwr(range(8),3))
        self.fm={D:sum(1<<c for c in set(D)) for D in self.D}
        self.next={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}) for D in self.D}
        for D in self.D:
            f=self.fm[D]
            self.safe[D]=[z for z in range(8) if not C[z]&f]+[8+t for t in T if not t&f]
        # Base game: accurately follow a robber on the scaffold; stepping to
        # any represented trace (even a patch trace) is initially terminal.
        for D in self.D:
            for z in self.safe[D]:
                if z>=8:continue
                w=self.w(D,z)
                for F in self.next[D]:
                    self.cl(-w,*[self.w(F,q) if q<8 else V[q-8] for q in self.safe[F]
                                 if self.near(z,q)==1])
        for D,z in [((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]:
            self.cl(self.w(D,z))
        self.count=Counter()

    def new(self):return self.top.id()
    def cl(self,*ls):
        a=set(ls)
        if 1 not in a and not any(-l in a for l in a):self.sol.add_clause(sorted(a-{-1}))
    def And(self,ls):
        a=frozenset(set(ls)-{1})
        if -1 in a or any(-l in a for l in a):return -1
        if not a:return 1
        if len(a)==1:return next(iter(a))
        if a not in self.ands:
            v=self.new()
            for l in a:self.cl(-v,l)
            self.cl(v,*[-l for l in a]);self.ands[a]=v
        return self.ands[a]
    def Or(self,ls):
        return -self.And(-l for l in ls)
    def cap(self,ls,k,g=1):
        if k<0:self.cl(-g)
        elif len(ls)>k:
            f=CardEnc.atmost(ls,bound=k,vpool=self.top)
            for c in f.clauses:self.cl(-g,*c)
    def w(self,D,z):
        if z>=8 and cls(z-8)=='O':return self.V[z-8]
        key=D,z
        if key not in self.st:
            self.st[key]=v=self.new()
            if z>=8:self.cl(-v,self.V[z-8])
        return self.st[key]
    def near(self,z,q):
        if z==q:return 1
        if z>q:z,q=q,z
        if q<8:return 1 if self.A[z]>>q&1 else -1
        if z<8:return 1 if (q-8)>>z&1 else -1
        t,u=z-8,q-8; key=t,u
        if key not in self.may:return -1
        if key in self.forced:return 1
        # A nonrepresentative copy might supply this transition; the flag
        # costs another unit on every scaffold vertex touched by that trace.
        return self.Or([self.edges[key],self.M[t],self.M[u]])
    def actual(self,z,q):
        if z>q:z,q=q,z
        if z<8:return self.near(z,q)
        return self.edges.get((z-8,q-8),-1)
    def cutpaths(self,mdl):
        used=[z for z in self.order if z<8 or self.V[z-8] in mdl]
        A=[0]*len(used)
        for (i,z),(j,q) in cb(enumerate(used),2):
            if self.actual(z,q) in mdl:A[i]|=1<<j;A[j]|=1<<i
        k=0
        for p in paths6(A):
            pp=[used[i] for i in p]
            self.cl(*[-self.V[z-8] for z in pp if z>=8],
                    *[(-1 if j==i+1 else 1)*self.actual(pp[i],pp[j]) for i,j in cb(range(6),2)])
            k+=1
            if k==28:break
        return k
    def game(self,mdl):
        fail=0
        for (D,z),w in list(self.st.items()):
            if w not in mdl:continue
            if z>=8 and self.zero[z-8]:continue
            for F in self.next[D]:
                # Construct terms once. A freshly created auxiliary literal
                # is not in this model; adding its defining clause is sound.
                key=F,z
                if key not in self.reqs:
                    self.reqs[key]=self.Or(self.And([self.near(z,q),self.w(F,q)])
                                           for q in self.safe[F] if self.near(z,q)!=-1)
                lit=self.reqs[key]
                if lit not in mdl:
                    self.cl(-w,lit);fail+=1
                    if fail==36:return fail
                    break
        return fail
    def test(self,s,end):
        assumptions=[self.gates[c,k] for c,k in zip("BJYU",(s[0]-2,s[1]-1,s[2]-1,s[3]))]
        while monotonic()<end:
            self.sol.conf_budget(600)
            val=self.sol.solve_limited(assumptions=assumptions)
            if val is False:return 'U'
            if val is None:continue
            mdl=set(self.sol.get_model());self.count['models']+=1
            if self.cutpaths(mdl):continue
            if self.game(mdl):continue
            return 'S'
        return '?'

raw="""2260 2350 2440 3250 3340 4240 4330 2252 2261 2270 2342 2351 2360 2441
2450 2531 2540 3242 3251 3260 3332 3341 3350 3431 3440 3530 4241 4250 4331
4340 4421 4430 4520 5231 5240 5321 5330 5420 6230 6320"""
todo=sorted([tuple(map(int,t)) for t in raw.split()],key=lambda s:(-sum(s),s))
res={s:{} for s in todo}; start=monotonic()
for ix,e in enumerate([1,2,3,6,7]):
    J=Trace(e)
    end=start+55*(ix+1)
    for k,s in enumerate(todo):
        if any(res[q].get(e)=='U' and all(a<=b for a,b in zip(s,q)) for q in todo):
            val='U'
        else:
            val=J.test(s,min(end,monotonic()+max(.20,(end-monotonic())/(len(todo)-k))))
        res[s][e]=val
    print("scaffold",e,Counter(res[s][e] for s in todo),J.count,flush=True)
    J.sol.delete()
print("Trace projection; S is not a full-patch survivor. Scaffold order 1,2,3,6,7; 0,4,5 already excluded.")
print([(''.join(map(str,s)),''.join(res[s].values())) for s in todo])
print("new exclusions", [s for s in todo if set(res[s].values())=={'U'}], "elapsed",round(monotonic()-start,2))
```
