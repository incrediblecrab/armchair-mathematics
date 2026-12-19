```python
from itertools import combinations as cb, product
from functools import lru_cache, reduce
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc

def bits(m):
    while m:
        h=m&-m; yield h.bit_length()-1; m^=h

small={}
for mask in range(1024):
    A=[0]*5
    for h,(i,j) in enumerate(cb(range(5),2)):
        if mask>>h&1:A[i]|=1<<j;A[j]|=1<<i
    rows=[]
    for r in range(1,32):
        if r.bit_count()+mask.bit_count()!=5:continue
        M=[a|((r>>i&1)<<5) for i,a in enumerate(A)]+[r]
        if sorted(a.bit_count() for a in M)!=[1,1,2,2,2,2]:continue
        seen=1
        for _ in range(5):seen|=reduce(int.__or__,(M[i] for i in bits(seen)),0)
        if seen==63:rows.append(r)
    if rows:small[mask]=rows

@lru_cache(None)
def tables(n):
    allr=(1<<(1<<n))-1
    Y=[(allr//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    heavy=sum(1<<r for r in range(1<<n) if r.bit_count()>11)
    return allr,Y,heavy

@lru_cache(14000)
def forbidden(n,p,e):
    allr,Y,_=tables(n);bad=0
    for r in small[e]:
        v=allr
        for i,j in enumerate(p):v&=Y[j] if r>>i&1 else ~Y[j]
        bad|=v
    return bad

class Game:
    def __init__(self,sig,bj):
        b,j,y,u=sig
        L=list("vxir")+list("B"*b+"J"*j+"Y"*y+"U"*u)
        self.n=n=len(L);self.P=(1<<n)-1;self.top=1;self.cache={};self.W={}
        self.s=Solver(name="g4");self.s.add_clause([1]);self.E=E=[[1]*n for _ in L]
        yes="vx vY xi xJ iB BU rB rJ rY rU".split()
        no="vi vr vB vJ vU xr xB xU ir iU".split()
        B=[i for i in range(n) if L[i]=='B'];J=[i for i in range(n) if L[i]=='J'];Y=[i for i in range(n) if L[i]=='Y']
        h,k,p,q=B[0],B[1],J[0],Y[0]
        zeros={(h,k),(h,p),(h,q),(2,p),(1,q),(2,q),(p,q)}
        if not bj:zeros.add((k,p))
        for a,c in cb(range(n),2):
            t=L[a]+L[c]
            E[a][c]=E[c][a]=(1 if t in yes or (a,c)==(k,q) else
                              -1 if t in no or (a,c) in zeros else self.new())
        for a in range(n):
            col=[l for i,l in enumerate(E[a]) if a!=i]
            lim=11-col.count(1);ls=[l for l in col if abs(l)!=1]
            if lim<0:self.add([])
            elif len(ls)>lim:
                f=CardEnc.atmost(ls,bound=lim,top_id=self.top);self.top=f.nv;self.s.append_formula(f.clauses)
        for a in range(4,n-1):
            if a in (h,k,p,q) or L[a]!=L[a+1]:continue
            eq=1
            for z in range(n):
                if z in (a,a+1):continue
                l,r=E[a][z],E[a+1][z]
                if l!=r:
                    self.add([-eq,l,-r])
                    eq=self.And((eq,-self.And((l,-r)),-self.And((r,-l))))
        root=self.w((0,1,2),3);self.add([root])
        for a,d,c in [(0,1,k),(0,2,p),(1,2,q)]:self.add([self.w((a,d,h),c)])
        for a in B:
            for z in B:
                wb=self.w((0,1,a),z)
                for t in Y:self.add([-wb,-self.w((1,2,a),t),E[z][t]])
                if not bj:
                    for t in J:self.add([-wb,-self.w((0,2,a),t),-E[z][t]])
            for z in J:
                for t in Y:self.add([-self.w((0,2,a),z),-self.w((1,2,a),t),-E[z][t]])
        for ds in product(*[[j for j in range(n) if E[i][j]!=-1] for i in (0,1,2)]):
            D=tuple(sorted(ds))
            self.add([-E[i][t] for i,t in enumerate(ds)]+[self.w(D,z) for z in range(3,n)])
        self.all,self.y,self.heavy=tables(n)
        self.subs=[(p,tuple(E[i][j] for i,j in cb(p,2))) for p in cb(range(n),5)]
        self.stats=Counter()

    def new(self):
        self.top+=1;return self.top
    def add(self,ls):
        a=set(ls)
        if 1 not in a and not any(-l in a for l in a):self.s.add_clause(sorted(a-{-1}))
    def And(self,ls):
        a=frozenset(set(ls)-{1})
        if -1 in a or any(-l in a for l in a):return -1
        if not a:return 1
        if len(a)==1:return next(iter(a))
        if a not in self.cache:
            v=self.new()
            for l in a:self.add([-v,l])
            self.add([v]+[-l for l in a]);self.cache[a]=v
        return self.cache[a]
    def w(self,D,z):
        key=D,z
        if key not in self.W:
            a=self.And(-self.E[z][d] for d in D)
            if a==-1:return -1
            v=self.new();self.W[key]=v;self.add([-v,a])
        return self.W[key]
    def paths(self,A):
        E=self.E;cnt=0
        def dfs(z,p,ban):
            if len(p)==6:
                if p[0]<z:yield p
            else:
                for q in bits(A[z]&~ban):yield from dfs(q,p+(q,),ban|A[z]|(1<<q))
        for z in range(len(A)):
            for p in dfs(z,(z,),1<<z):
                self.add([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in cb(range(6),2)])
                cnt+=1
                if cnt==64:return cnt
        return cnt
    def data(self,M,A):
        n,Y=self.n,self.y
        good=self.all&~(Y[3]|self.heavy);cons=[]
        for z,az in enumerate(A):
            if az.bit_count()==11:
                cons.append((Y[z],tuple(self.E[z][j] for j in bits(az) if self.E[z][j]!=1)))
                good&=~Y[z]
        for p,ls in self.subs:
            e=sum((l in M)<<h for h,l in enumerate(ls))
            if e not in small:continue
            f=tuple(l if l in M else -l for l in ls if abs(l)!=1)
            bad=forbidden(n,p,e);cons.append((bad,f));good&=~bad
        cons.sort(key=lambda t:len(t[1]))
        return good,cons
    def check(self,M,A):
        P,E,Y=self.P,self.E,self.y;C=[a|1<<j for j,a in enumerate(A)]
        data=None;memo={};cnt=0
        for (D,z),w in list(self.W.items()):
            if w not in M or (D,z)==((0,1,2),3):continue
            for ds in product(*(bits(C[d]) for d in D)):
                cand=C[z]&~(C[ds[0]]|C[ds[1]]|C[ds[2]])
                F=tuple(sorted(ds))
                if any(self.W.get((F,t),-1) in M for t in bits(cand)):continue
                key=F,z
                if key not in memo:
                    if data is None:data=self.data(M,A)
                    good,cons=data
                    rows=Y[z]&~(Y[3]|self.heavy|Y[F[0]]|Y[F[1]]|Y[F[2]])
                    if rows&good:memo[key]=None
                    else:
                        core=set()
                        for bad,facts in cons:
                            if rows&bad:
                                rows&=~bad;core.update(facts)
                                if not rows:break
                        assert not rows
                        memo[key]=[-l for l in core]+[self.And((E[z][q],self.w(F,q))) for q in range(self.n) if E[z][q]!=-1]
                if memo[key] is not None:
                    self.add([-w]+[-E[d][t] for d,t in zip(D,ds)]+memo[key]);cnt+=1
                    break
            if cnt==48:break
        return cnt
    def test(self,end):
        while monotonic()<end:
            self.s.conf_budget(1800);ok=self.s.solve_limited()
            if ok is None:continue
            if not ok:return "U",None
            M=set(self.s.get_model())
            A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M) for i,row in enumerate(self.E)]
            self.stats["models"]+=1
            if self.paths(A):continue
            self.stats["clean"]+=1
            if not self.check(M,A):return "S",A
        return "?",None

todo="""3242 3251 3260 3332 3341 3350 3431 3440 3530 4241 4250 4331 4340
4421 4430 4520 5231 5240 5321 5330 5420 6230 6320 3250 3340 4240 4330""".split()
both=set("4241 4250 4340 5240 4240".split())
start=monotonic();out=[]
for ix,t in enumerate(todo):
    game=Game(tuple(map(int,t)),t in both)
    try:outcome,A=game.test(min(start+275,monotonic()+9.8))
    finally:game.s.delete()
    out.append((t,outcome,dict(game.stats)))
    if A:print("independent-row fixed point only:",t,A,flush=True)
print("All B-entry witnesses constrained simultaneously by turn 9. U is conclusive; S still allows branch-specific outside rows.")
print(out)
print("elapsed",round(monotonic()-start,2))
```
