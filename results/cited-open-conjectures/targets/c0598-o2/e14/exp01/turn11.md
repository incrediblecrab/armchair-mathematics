```python
from itertools import combinations as cb, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc

def bits(m):
    while m:
        h=m&-m;yield h.bit_length()-1;m^=h

def paths(A,k,starts=None):
    def dfs(z,p,ban):
        if len(p)==k:
            yield p;return
        for j in bits(A[z]&~ban):
            yield from dfs(j,p+(j,),ban|A[z]|(1<<j))
    for j in range(len(A)) if starts is None else starts:
        yield from dfs(j,(j,),1<<j)

class Joint:
    def __init__(self,s,both):
        b,j,y,u=s
        L=list("vxirBBJY")+"B"*(b-2) if False else list("vxirBBJY"+"B"*(b-2)+"J"*(j-1)+"Y"*(y-1)+"U"*u)
        self.n=n=len(L);L+=["O"]*(9-j);self.N=N=len(L);self.P=(1<<n)-1
        self.L=L;self.top=1;self.cache={};self.W={};self.reqs={}
        self.s=Solver(name="cadical195");self.s.add_clause([1]);self.stats=Counter()
        self.E=E=[[1]*N for _ in L]
        yes="vx vY xi xJ iB BU rB rJ rY rU".split()
        no="vi vr vB vJ vU xr xB xU ir iU rO".split()
        zeros={(4,5),(4,6),(4,7),(2,6),(1,7),(2,7),(6,7)}
        if not both:zeros.add((5,6))
        for a,c in cb(range(N),2):
            t=L[a]+L[c]
            if t in yes or t[::-1] in yes or (a,c)==(5,7):l=1
            elif t in no or t[::-1] in no or (a,c) in zeros:l=-1
            else:l=self.new()
            E[a][c]=E[c][a]=l
        for o in range(n,N):
            for z in range(N):
                if z not in (1,o):self.cl(-E[o][z],E[1][o])
        for z in range(N):
            ls=[l for j,l in enumerate(E[z]) if j!=z]
            lim=11-ls.count(1);vs=[l for l in ls if abs(l)!=1]
            if lim<0:self.cl()
            elif len(vs)>lim:
                f=CardEnc.atmost(vs,bound=lim,top_id=self.top);self.top=f.nv;self.s.append_formula(f.clauses)
        for a in range(8,N-1):
            if L[a]!=L[a+1]:continue
            eq=1
            for z in range(N):
                if z in (a,a+1):continue
                l,r=E[a][z],E[a+1][z]
                if l!=r:
                    self.cl(-eq,l,-r)
                    eq=self.And((eq,-self.And((l,-r)),-self.And((r,-l))))
        # Eagerly forbid P6 with at most two non-scaffold vertices,
        # without requiring any edge incident to them to be known first.
        def eager(p,other,facts):
            if len(p)==6:
                if p[0]<p[-1]:self.cl(*[-l for l in facts])
                return
            for z in range(N):
                if z in p or (other==2 and z>=8):continue
                req=[E[p[-1]][z]]+[-E[i][z] for i in p[:-1]]
                if -1 not in req:eager(p+(z,),other+(z>=8),facts+[l for l in req if l!=1])
        for z in range(N):eager((z,),int(z>=8),[])
        for ds in product(*(self.options(z) for z in range(3))):
            D=tuple(sorted(ds))
            self.cl(*[-E[z][t] for z,t in enumerate(ds)],*[self.w(D,q) for q in range(3,n)])
        B=[i for i,t in enumerate(L) if t=='B']
        J=[i for i,t in enumerate(L) if t=='J']
        Y=[i for i,t in enumerate(L) if t=='Y']
        certs=[((0,1,4),5),((0,2,4),6),((1,2,4),7)]
        for D,z in certs:self.cl(self.w(D,z))
        for a in B:
            for z in B:
                wb=self.w((0,1,a),z)
                for t in Y:self.cl(-wb,-self.w((1,2,a),t),E[z][t])
                if not both:
                    for t in J:self.cl(-wb,-self.w((0,2,a),t),-E[z][t])
            for z in J:
                for t in Y:self.cl(-self.w((0,2,a),z),-self.w((1,2,a),t),-E[z][t])
        # Static P5 implications already generate shared-roster constraints
        # on many of the first opponent's follow-ups.
        for D,z in certs:
            for ds in product(*(self.options(c) for c in D)):
                self.pathrule(D,z,ds,static=True)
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
    def options(self,c):return [z for z in range(self.n) if self.E[c][z]!=-1]
    def w(self,D,z):
        key=D,z
        if key not in self.W:
            a=self.And(-self.E[z][d] for d in D)
            if a==-1:return -1
            v=self.new();self.W[key]=v;self.cl(-v,a)
        return self.W[key]
    def req(self,F,z):
        key=F,z
        if key not in self.reqs:
            E=self.E
            self.reqs[key]=-self.And(-self.And([E[z][q],self.w(F,q) if q<self.n else
                                                 self.And(-E[q][c] for c in F)])
                                     for q in range(self.N) if E[z][q]!=-1)
        return self.reqs[key]
    def pathrule(self,D,z,ds,static=False,A=None):
        # If z begins an induced P5 whose remaining four vertices cannot
        # touch an unrepresented safe row, there is no such outside reply.
        E=self.E;F=tuple(sorted(ds))
        if z in (1,3) or z in F:
            self.cl(-self.w(D,z),*[-E[c][a] for c,a in zip(D,ds)],self.req(F,z));return True
        S=set(F)|{1,3}; S.discard(z)
        if len(S)<4:return False
        def walk(p,avail,facts):
            if len(p)==5:
                self.cl(-self.w(D,z),*[-E[c][a] for c,a in zip(D,ds)],*[-l for l in facts],self.req(F,z))
                return True
            used=False
            for t in avail:
                ls=[E[p[-1]][t]]+[-E[c][t] for c in p[:-1]]
                if -1 in ls:continue
                if A is not None and (not A[p[-1]]>>t&1 or any(A[c]>>t&1 for c in p[:-1])):continue
                found=walk(p+(t,),avail-{t},facts+[l for l in ls if l!=1])
                used|=found
                if used and not static:return True
            return used
        return walk((z,),S,[])
    def run(self,end):
        E=self.E;P=self.P
        while monotonic()<end:
            self.s.conf_budget(1800);ok=self.s.solve_limited()
            if ok is None:continue
            if not ok:return "U"
            M=set(self.s.get_model())
            A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M) for i,row in enumerate(E)]
            C=[a|1<<j for j,a in enumerate(A)]
            self.stats["models"]+=1;hits=0
            for (D,z),w in list(self.W.items()):
                if w not in M:continue
                for ds in product(*(bits(C[d]&P) for d in D)):
                    cand=C[z]&~(C[ds[0]]|C[ds[1]]|C[ds[2]])
                    if cand&~P:continue
                    F=tuple(sorted(ds))
                    if any(self.W.get((F,t),-1) in M for t in bits(cand)):continue
                    if self.pathrule(D,z,ds,A=A):
                        hits+=1;break
                if hits>=40:break
            if hits:continue
            for p in paths(A,6):
                if p[0]>p[-1]:continue
                self.cl(*[(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in cb(range(6),2)])
                hits+=1
                if hits>=40:break
            if not hits:return "R"
        return "?"

todo="3251 3260 3350 3440 3530 4241 4250 4340 4430 5240 5330".split()
both=set("4241 4250 4340 5240".split());start=monotonic();out=[]
for ix,t in enumerate(todo):
    J=Joint(tuple(map(int,t)),t in both)
    try:outcome=J.run(min(start+278,monotonic()+max(2,(start+275-monotonic())/(len(todo)-ix))))
    finally:J.s.delete()
    out.append((t,outcome,J.stats['models']))
    print(out[-1],flush=True)
print("Joint x-roster; non-x exits relaxed unless excluded by the endpoint P5 implication. R is only feasibility of the relaxation.")
print("elapsed",round(monotonic()-start,2))
```
