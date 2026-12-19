```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from time import monotonic
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc

def bits(m):
    while m:
        h=m&-m; yield h.bit_length()-1; m^=h

def paths(A,k,starts=None):
    def dfs(p,ban):
        if len(p)==k:
            yield p; return
        a=p[-1]
        for j in bits(A[a]&~ban):
            yield from dfs(p+(j,),ban|A[a]|(1<<j))
    for j in range(len(A)) if starts is None else starts:
        yield from dfs((j,),1<<j)

class Joint:
    def __init__(self,sig):
        self.s=Solver(name="g4"); self.s.add_clause([1]); self.top=1
        self.cache={}; self.known=set(); self.state={}; self.stats=Counter()
        L=list("vxir")+[c for c,k in zip("BJYU",sig) for _ in range(k)]
        self.n=n=len(L); self.P=(1<<n)-1
        self.ord=[1,0,2]+list(range(4,n))
        self.rank={z:k for k,z in enumerate(self.ord)}
        self.rows={}; self.anchor=[]
        E=[[1]*n for _ in L]; self.E=E
        yes="vx vY xi xJ iB BU rB rJ rY rU".split()
        no="vi vr vB vJ vU xr xB xU ir iU".split()
        for i,j in cb(range(n),2):
            t=L[i]+L[j]
            E[i][j]=E[j][i]=1 if t in yes else -1 if t in no else self.new()
        self.sym(E,L)
        # Each outside vertex with a patch neighbor has a unique first
        # patch neighbor. All branches use this same roster, without clones.
        for h,a in enumerate(self.ord):
            room=12-E[a].count(1)
            prev=None
            for _ in range(room):
                block=[-1]*n
                for z in self.ord[h:]:block[z]=self.new()
                for z in self.ord[h+1:]: self.cl(-block[z],block[a])
                if prev is not None:
                    self.lex([prev[z] for z in self.ord[h:]],
                             [block[z] for z in self.ord[h:]])
                self.anchor.append(h); self.rows[n+len(self.anchor)-1]=block; prev=block
        self.N=N=n+len(self.anchor); self.oo={}
        for z in range(n):
            ls=[self.e(z,j) for j in range(N) if z!=j]
            self.cap(ls,11)
            if z==0:self.cap([-l for l in ls],len(ls)-11)
        self.rootD={}
        for ds in product(*[[j for j in range(n) if E[z][j]!=-1] for z in range(3)]):
            D=tuple(sorted(ds)); self.rootD.setdefault(D,[]).append(ds)
        for D,assign in self.rootD.items():
            W=[self.w(D,z) for z in range(3,n)]
            for ds in assign:self.cl(*[-E[z][j] for z,j in enumerate(ds)],*W)
        self.oocaps=set()
    def new(self):
        self.top+=1;return self.top
    def cl(self,*ls):
        a=set(ls)
        if 1 not in a and not any(-l in a for l in a):self.s.add_clause(sorted(a-{-1}))
    def And(self,ls):
        a=frozenset(set(ls)-{1})
        if -1 in a or any(-l in a for l in a):return -1
        if not a:return 1
        if len(a)==1:return next(iter(a))
        if a not in self.cache:
            v=self.new()
            for l in a:self.cl(-v,l)
            self.cl(v,*[-l for l in a]);self.cache[a]=v
        return self.cache[a]
    def cap(self,ls,k):
        k-=ls.count(1); ls=[l for l in ls if abs(l)!=1]
        if k<0:self.cl()
        elif k==0:
            for l in ls:self.cl(-l)
        elif len(ls)>k:
            f=CardEnc.atmost(ls,bound=k,top_id=self.top);self.top=f.nv;self.s.append_formula(f.clauses)
    def lex(self,a,b):
        eq=1
        for u,v in zip(a,b):
            if u==v:continue
            self.cl(-eq,u,-v);eq=self.And([eq,-self.And([u,-v]),-self.And([v,-u])])
    def sym(self,E,L):
        for i in range(4,len(L)-1):
            if L[i]==L[i+1]:
                J=[j for j in range(len(L)) if j not in (i,i+1)]
                self.lex([E[i][j] for j in J],[E[i+1][j] for j in J])
    def e(self,i,j):
        if i==j:return 1
        if i>j:i,j=j,i
        if j<self.n:return self.E[i][j]
        if i<self.n:return self.rows[j][i]
        if (i,j) not in self.oo:
            self.oo[i,j]=l=self.new()
            for o in (i,j):self.cl(-l,self.rows[o][self.ord[self.anchor[o-self.n]]])
        return self.oo[i,j]
    def w(self,D,z):
        key=(D,z)
        if key not in self.state:
            a=self.And([-self.e(c,z) for c in D])
            if a==-1:return -1
            q=self.new(); self.state[key]=q; self.cl(-q,a)
        return self.state[key]
    def graph(self,M):
        n,N=self.n,self.N
        A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M) for i,row in enumerate(self.E)]+[0]*(N-n)
        for o,row in self.rows.items():
            for j,l in enumerate(row):
                if l in M:A[o]|=1<<j; A[j]|=1<<o
        for (i,j),l in self.oo.items():
            if l in M:A[i]|=1<<j;A[j]|=1<<i
        return A
    def pathfacts(self,p):
        return [self.e(i,j)*(1 if h==g+1 else -1)
                for (g,i),(h,j) in cb(enumerate(p),2)]
    def cutpaths(self,A,full):
        n=self.n; P=self.P; cuts=0
        # A P6 with just one outsider forbids its five-bit projection
        # simultaneously on EVERY roster entry.
        if not full:
            A=[z&P for z in A[:n]]
        for p in paths(A,6):
            if p[0]>p[-1]:continue
            out=[i for i,z in enumerate(p) if z>=n]
            if len(out)==1:
                k=out[0]; key=tuple(-1 if i==k else j for i,j in enumerate(p))
                if key in self.known:continue
                self.known.add(key)
                internal=[self.e(i,j)*(1 if b==a+1 else -1)
                          for (a,i),(b,j) in cb(enumerate(p),2) if k not in (a,b)]
                gate=self.And(internal)
                for o in self.rows:
                    self.cl(-gate,*[self.e(o,j)*(-1 if abs(i-k)==1 else 1)
                                    for i,j in enumerate(p) if i!=k])
            else:
                self.cl(*[-l for l in self.pathfacts(p)])
            cuts+=1
            if cuts>=36:break
        return cuts
    def game(self,A,M,deep):
        n=self.n; P=self.P; E=self.E
        C=[a|1<<j for j,a in enumerate(A)]
        p5={}
        def addcut(D,z,ds):
            F=tuple(sorted(ds)); ban={3,*F}
            if z not in p5:p5[z]=list(paths([a&P for a in A[:n]],5,[z]))
            # A row hitting z must also hit another vertex of any induced
            # P5 starting at z. Exclude late-anchor slots under this premise.
            best=len(self.ord); premise=[]
            for p in p5[z]:
                b=max((self.rank[t] for t in p[1:] if t not in ban),default=-1)
                if b<best:best=b;premise=self.pathfacts(p)
                if b<0:break
            opts=[]
            for t in range(n):
                e=E[z][t]
                if e!=-1:
                    safe=self.w(F,t) if deep else self.And([-E[t][c] for c in F])
                    opts.append(self.And([e,safe]))
            for o,h in zip(self.rows,self.anchor):
                if h<=best:
                    opts.append(self.And([self.e(z,o)]+[-self.e(c,o) for c in F]))
            self.cl(-self.w(D,z),*[-E[a][b] for a,b in zip(D,ds)],*[-l for l in premise],*opts)
        fail=0
        for (D,z),w in list(self.state.items()):
            if w not in M:continue
            if not deep and D not in self.rootD:continue
            if D in self.rootD and not deep and not any(all(C[c]>>b&1 for c,b in enumerate(ds)) for ds in self.rootD[D]):continue
            for ds in product(*(bits(C[c]&P) for c in D)):
                cand=C[z]&~(C[ds[0]]|C[ds[1]]|C[ds[2]])
                if cand&~P:continue
                if cand:
                    if not deep:continue
                    F=tuple(sorted(ds))
                    if any(self.state.get((F,t),-1) in M for t in bits(cand)):continue
                addcut(D,z,ds); fail+=1
                if fail>=48:return fail
                break
        return fail
    def run(self,end):
        while monotonic()<end:
            self.s.conf_budget(600); ok=self.s.solve_limited()
            if ok is None:continue
            if not ok:return "U",None
            M=set(self.s.get_model()); A=self.graph(M)
            self.stats["models"]+=1
            k=self.cutpaths(A,False)
            g=self.game(A,M,False)
            if k or g:continue
            k=self.cutpaths(A,True)
            if k:continue
            over=[o for o in self.rows if A[o].bit_count()>11]
            if over:
                for o in over:
                    assert o not in self.oocaps
                    self.cap([self.e(o,j) for j in range(self.N) if j!=o],11)
                    self.oocaps.add(o)
                continue
            self.stats["two"]+=1
            if self.game(A,M,True):continue
            used=[i for i,a in enumerate(A) if a]
            return "S",[sum(1<<k for k,j in enumerate(used) if A[i]>>j&1) for i in used]
        return "?",None

raw="""2260 2350 2440 3250 3340 4240 4330 2252 2261 2270 2342 2351 2360 2441
2450 2531 2540 3242 3251 3260 3332 3341 3350 3431 3440 3530 4241 4250 4331
4340 4421 4430 4520 5231 5240 5321 5330 5420 6230 6320"""
todo=raw.split()
assert len(set(todo))==40
st=monotonic(); out=[]
for t in todo:
    J=Joint(tuple(map(int,t)))
    try:v,A=J.run(min(st+277,monotonic()+5.8))
    finally:J.s.delete()
    out.append((t,v,J.stats["models"],J.stats["two"]))
    if A:print("LOCAL ONLY",t,A,flush=True)
    if monotonic()-st>=277:break
print("Full joint roster, exact degree(v)=11, unrestricted number of rounds inside patch.")
print("signature, status, models visited, two-round joint models:",out)
print("unattempted",todo[len(out):],"elapsed",round(monotonic()-st,2))
```
