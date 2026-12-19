```python
from itertools import combinations as cb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        h=m&-m; yield h.bit_length()-1; m^=h

def paths6(A):
    def dfs(p,ban):
        if len(p)==6:
            if p[0]<p[-1]:yield p
        else:
            z=p[-1]
            for i in bits(A[z]&~ban):yield from dfs(p+(i,),ban|A[z]|(1<<i))
    for z in range(len(A)):yield from dfs((z,),1<<z)

# All 360 labelled induced six-path patterns, indexed by the first
# four vertices, the fifth vertex's trace, and the last edge.
one={}; two={}
def mask(pairs,edges):
    return sum((tuple(sorted(q)) in edges)<<h for h,q in enumerate(pairs))
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    edges={tuple(sorted(q)) for q in zip(p,p[1:])}
    def trace(i,k):return mask(((j,i) for j in range(k)),edges)
    one.setdefault(mask(cb(range(5),2),edges),set()).add(trace(5,5))
    key=mask(cb(range(4),2),edges),trace(4,4),int((4,5) in edges)
    two.setdefault(key,set()).add(trace(5,4))

def seed(e,t):
    A=[0]*9
    for a,b in [(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),
                (3,4),(3,5),(3,6),(3,7),(5,7),(0,8),(3,8)]+(
                [(5,6)] if e==3 else [])+[(z,8) for h,z in enumerate([4,6,7]) if t>>h&1]:
        A[a]|=1<<b;A[b]|=1<<a
    return A

def role(t):
    return ('O' if not t&8 else 'Y' if t&1 else 'J' if t&2
            else 'B' if t&4 else 'U')

@lru_cache(None)
def projections(p):
    groups=[0]*(1<<len(p)); ids=[]
    for t in range(512):
        k=sum(((t>>j)&1)<<i for i,j in enumerate(p))
        groups[k]|=1<<t;ids.append(k)
    return groups,ids

class Test:
    def __init__(self,e,t):
        self.A=A=seed(e,t); self.e=e
        self.C=C=[a|1<<z for z,a in enumerate(A)]
        self.p=IDPool(start_from=2); self.s=Solver(name="g4");self.s.add_clause([1])
        self.ands={};self.W={};self.rules={};self.stats=Counter()
        self.valid=valid=(1<<512)-1
        self.compat={}
        def code(p):return sum(((A[i]>>j)&1)<<h for h,(i,j) in enumerate(cb(p,2)))
        for p in cb(range(9),5):
            g,_=projections(p)
            for k in one.get(code(p),()):valid&=~g[k]
        T=[t for t in range(1,512) if valid>>t&1 and (role(t)!='U' or t&48==48)]
        self.T=T; self.V=V={t:self.p.id() for t in T}
        self.B=B={t:self.p.id() for t in T}
        for t in T:self.cl(-B[t],V[t])
        bad=[[0]*512 for _ in range(2)]
        for p in cb(range(9),4):
            g,ids=projections(p); e4=code(p)
            for edge in (0,1):
                f=[sum(g[u] for u in two.get((e4,k,edge),())) for k in range(16)]
                for t in T:bad[edge][t]|=f[ids[t]]
        self.zero={t:not bad[1][t]&1 for t in T}
        self.edge={};self.forced=set();self.may=set()
        caps={t:[] for t in T}
        for t,u in cb(T,2):
            c0=not(bad[0][t]>>u&1) and {role(t),role(u)}!={'B','U'}
            c1=not(bad[1][t]>>u&1)
            if not c0 and not c1:self.cl(-V[t],-V[u]);continue
            if not c1:continue
            self.may.add((t,u))
            if not c0:
                self.forced.add((t,u));l=self.And([V[t],V[u]])
                caps[t].append(B[u]);caps[u].append(B[t])
            else:
                l=self.p.id();self.cl(-l,V[t]);self.cl(-l,V[u])
            self.edge[t,u]=l;caps[t].append(l);caps[u].append(l)
        for t in T:self.cap(caps[t],11-t.bit_count(),V[t])
        for z,a in enumerate(A):
            self.cap([l for t in T if t>>z&1 for l in (V[t],B[t])],11-a.bit_count())
        self.gates={}
        for c in "BJYU":
            lits=[l for t in T if role(t)==c for l in (V[t],B[t])]
            for k in range(8):
                g=self.p.id();self.cap(lits,k,g);self.gates[c,k]=g
        Ds=list(cwr(range(9),3))
        self.fm={D:sum(1<<c for c in set(D)) for D in Ds}
        self.moves={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}) for D in Ds}
        self.safe={D:[z for z in range(9) if not C[z]&self.fm[D]]+
                   [9+t for t in T if not t&self.fm[D]] for D in Ds}
        self.roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7),((1,2,5),8)]
        for D,z in self.roots:self.cl(self.w(D,z))
        for D in Ds:
            for z in self.safe[D]:
                if z>=9:break
                w=self.w(D,z)
                for F in self.moves[D]:
                    self.cl(-w,*[self.w(F,q) if q<9 else V[q-9] for q in self.safe[F] if self.near(z,q)==1])

    def cl(self,*ls):
        a=set(ls)
        if 1 not in a and not any(-l in a for l in a):self.s.add_clause(sorted(a-{-1}))
    def And(self,ls):
        a=frozenset(set(ls)-{1})
        if -1 in a or any(-l in a for l in a):return -1
        if not a:return 1
        if len(a)==1:return next(iter(a))
        if a not in self.ands:
            v=self.p.id()
            for l in a:self.cl(-v,l)
            self.cl(v,*[-l for l in a]);self.ands[a]=v
        return self.ands[a]
    def Or(self,ls):return -self.And(-l for l in ls)
    def cap(self,ls,k,g=1):
        if k<0:self.cl(-g)
        elif len(ls)>k:
            for c in CardEnc.atmost(ls,bound=k,vpool=self.p).clauses:self.s.add_clause(c if g==1 else [-g]+c)
    def w(self,D,z):
        if z>=9 and role(z-9)=='O':return self.V[z-9]
        if (D,z) not in self.W:
            v=self.p.id();self.W[D,z]=v
            if z>=9:self.cl(-v,self.V[z-9])
        return self.W[D,z]
    def near(self,z,q,actual=False):
        if z==q:return 1
        if z>q:z,q=q,z
        if q<9:return 1 if self.A[z]>>q&1 else -1
        if z<9:return 1 if (q-9)>>z&1 else -1
        t,u=z-9,q-9
        if actual:return self.edge.get((t,u),-1)
        if (t,u) not in self.may:return -1
        if (t,u) in self.forced:return 1
        return self.Or([self.edge[t,u],self.B[t],self.B[u]])
    def cut(self,M):
        used=list(range(9))+[9+t for t in self.T if self.V[t] in M]
        A=[0]*len(used)
        for (i,z),(j,q) in cb(enumerate(used),2):
            if self.near(z,q,True) in M:A[i]|=1<<j;A[j]|=1<<i
        k=0
        for p in paths6(A):
            v=[used[i] for i in p]
            self.cl(*[-self.V[z-9] for z in v if z>=9],
                    *[(-1 if j==i+1 else 1)*self.near(v[i],v[j],True) for i,j in cb(range(6),2)])
            k+=1
            if k==28:break
        return k
    def copcut(self,M):
        # Even a cop move from a certified named state onto representatives
        # of selected patch traces must have a safe reply. z is named, so
        # a zero-trace vertex can never be this reply.
        active=[9+t for t in self.T if self.V[t] in M]
        patch=list(range(9))+[q for q in active if role(q-9)!='O']
        for D,z in self.roots:
            opts=[(c,[q for q in patch if self.near(c,q)==1]) for c in D]
            for F in product(*(qs for c,qs in opts)):
                if max(F)<9:continue
                def avoid(q,c):
                    if c<9 or q<9:return -self.near(q,c,True)
                    if c==q:return self.B[q-9]
                    a,b=sorted((c-9,q-9))
                    if (a,b) in self.forced:return -1
                    return self.Or([-self.edge.get((a,b),-1),self.B[q-9]])
                if any(self.near(z,q)==1 and all(avoid(q,c) in M for c in F)
                       for q in list(range(9))+active):continue
                self.cl(*[-self.V[c-9] for c in F if c>=9],
                        *[self.And(([self.V[q-9]] if q>=9 else [])+
                                   [avoid(q,c) for c in F])
                          for q in list(range(9))+[9+t for t in self.T] if self.near(z,q)==1])
                return True
        return False
    def game(self,M):
        k=0
        for (D,z),w in list(self.W.items()):
            if w not in M or (z>=9 and self.zero[z-9]):continue
            for F in self.moves[D]:
                if (F,z) not in self.rules:
                    self.rules[F,z]=self.Or(self.And([self.near(z,q),self.w(F,q)])
                                             for q in self.safe[F] if self.near(z,q)!=-1)
                lit=self.rules[F,z]
                if lit not in M:
                    self.cl(-w,lit);k+=1;break
            if k==32:break
        return k
    def test(self,s,end):
        asm=[self.gates[c,k-d] for c,k,d in zip("BJYU",s,(2,1,2,0))]
        while monotonic()<end:
            self.s.conf_budget(600);v=self.s.solve_limited(assumptions=asm)
            if v is False:return 'U'
            if v is None:continue
            M=set(self.s.get_model());self.stats['models']+=1
            if self.cut(M) or self.copcut(M) or self.game(M):continue
            return 'R'
        return '?'

todo="3251 3260 3350 3440 3530 4241 4250 4340 4430 5240 5330".split()
both=set("4241 4250 4340 5240".split())
cases=[(e,t) for e in (2,3) for t in range(8) if next(paths6(seed(e,t)),None) is None]
print("P6-free nine-vertex seeds (scaffold type, trace bits of y1 on b0,j0,y0):",cases,flush=True)
start=monotonic();res={s:[] for s in todo}
for ix,(e,t) in enumerate(cases):
    relevant=[s for s in todo if e==2 or s in both]
    if monotonic()>start+268:
        for s in relevant:res[s].append('?')
        continue
    J=Test(e,t);end=start+275*(ix+1)/len(cases)
    vals=[]
    for k,s in enumerate(relevant):
        v=J.test(tuple(map(int,s)),min(end,monotonic()+max(.3,(end-monotonic())/(len(relevant)-k))))
        res[s].append(v);vals.append(v)
    print(e,t,"".join(vals),"models",J.stats["models"],flush=True)
    J.s.delete()
print("9-vertex shared trace projection (R = relaxation only).",res)
print("new exclusions",[s for s in todo if set(res[s])=={'U'}],"elapsed",round(monotonic()-start,2))
```
