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
            for j in bits(A[p[-1]]&~ban):
                yield from dfs(p+(j,),ban|A[p[-1]]|(1<<j))
    for j in range(len(A)):yield from dfs((j,),1<<j)

one={};two={}
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    edge={tuple(sorted(q)) for q in zip(p,p[1:])}
    def mask(it):return sum((q in edge)<<h for h,q in enumerate(it))
    def tr(j,n):return mask((i,j) for i in range(n))
    one.setdefault(mask(cb(range(5),2)),set()).add(tr(5,5))
    two.setdefault((mask(cb(range(4),2)),tr(4,4),int((4,5) in edge)),set()).add(tr(5,4))

def seed(e,t):
    n=8+(t is not None)
    A=[0]*n
    edges=[(0,1),(1,2),(2,4),(2,5),(1,6),(0,7),(3,4),(3,5),(3,6),(3,7)]
    edges += [q for h,q in enumerate([(5,6),(5,7),(6,7)]) if e>>h&1]
    if t is not None:
        edges += [(0,8),(3,8)]+[(j,8) for h,j in enumerate((4,6,7)) if t>>h&1]
    for i,j in edges:A[i]|=1<<j;A[j]|=1<<i
    return A

def role(t):
    return 'O' if not t&8 else 'Y' if t&1 else 'J' if t&2 else 'B' if t&4 else 'U'

@lru_cache(None)
def projections(n,p):
    groups=[0]*(1<<len(p)); ids=[]
    for t in range(1<<n):
        k=sum(((t>>j)&1)<<i for i,j in enumerate(p))
        groups[k]|=1<<t;ids.append(k)
    return groups,ids

class Test:
    def __init__(self,A):
        self.A=A;self.n=n=len(A);self.C=C=[a|1<<j for j,a in enumerate(A)]
        self.p=IDPool(start_from=2);self.s=Solver(name="g4");self.s.add_clause([1])
        self.ands={};self.W={};self.rules={};self.count=Counter()
        def code(p):return sum(((A[i]>>j)&1)<<h for h,(i,j) in enumerate(cb(p,2)))
        valid=(1<<(1<<n))-1
        for p in cb(range(n),5):
            g,_=projections(n,p)
            for k in one.get(code(p),()):valid&=~g[k]
        T=[t for t in range(1,1<<n) if valid>>t&1 and (role(t)!='U' or t&48==48)]
        self.T=T;self.V=V={t:self.p.id() for t in T};self.B=B={t:self.p.id() for t in T}
        for t in T:self.cl(-B[t],V[t])
        bad=[[0]*(1<<n) for _ in range(2)]
        for p in cb(range(n),4):
            g,ids=projections(n,p);e4=code(p)
            for edge in (0,1):
                f=[sum(g[u] for u in two.get((e4,k,edge),())) for k in range(16)]
                for t in T:bad[edge][t]|=f[ids[t]]
        self.zero={t:not bad[1][t]&1 for t in T}
        self.edge={};self.forced=set()
        caps={t:[] for t in T}
        for t,u in cb(T,2):
            c0=not(bad[0][t]>>u&1) and {role(t),role(u)}!={'B','U'}
            c1=not(bad[1][t]>>u&1)
            if not c0 and not c1:self.cl(-V[t],-V[u]);continue
            if not c1:continue
            if not c0:
                self.forced.add((t,u));l=self.And((V[t],V[u]))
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
        Ds=list(cwr(range(n),3))
        self.fm={D:sum(1<<c for c in set(D)) for D in Ds}
        self.moves={D:sorted({tuple(sorted(f)) for f in product(*(bits(C[c]) for c in D))}) for D in Ds}
        self.safe={D:[z for z in range(n) if not C[z]&self.fm[D]]+
                   [n+t for t in T if not t&self.fm[D]] for D in Ds}
        self.roots=[((0,1,2),3),((0,1,4),5),((0,2,4),6),((1,2,4),7)]
        if n==9:self.roots.append(((1,2,5),8))
        for D,z in self.roots:self.cl(self.w(D,z))
        for D in Ds:
            for z in self.safe[D]:
                if z>=n:break
                w=self.w(D,z)
                for F in self.moves[D]:
                    self.cl(-w,*[self.w(F,q) if q<n else V[q-n] for q in self.safe[F] if self.near(z,q)==1])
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
        n=self.n
        if z>=n and role(z-n)=='O':return self.V[z-n]
        if (D,z) not in self.W:
            v=self.p.id();self.W[D,z]=v
            if z>=n:self.cl(-v,self.V[z-n])
        return self.W[D,z]
    def near(self,z,q,actual=False):
        if z==q:return 1
        if z>q:z,q=q,z
        n=self.n
        if q<n:return 1 if self.A[z]>>q&1 else -1
        if z<n:return 1 if (q-n)>>z&1 else -1
        a,b=z-n,q-n;l=self.edge.get((a,b),-1)
        if actual or l==-1:return l
        if (a,b) in self.forced:return 1
        return self.Or((l,self.B[a],self.B[b]))
    def cut(self,M,used):
        n=self.n;A=[0]*len(used)
        for (i,z),(j,q) in cb(enumerate(used),2):
            if self.near(z,q,True) in M:A[i]|=1<<j;A[j]|=1<<i
        k=0
        for p in paths6(A):
            v=[used[i] for i in p]
            self.cl(*[-self.V[z-n] for z in v if z>=n],
                    *[(-1 if j==i+1 else 1)*self.near(v[i],v[j],True) for i,j in cb(range(6),2)])
            k+=1
            if k==28:break
        return k
    def copcut(self,M,used):
        n=self.n
        patch=[q for q in used if q<n or role(q-n)!='O']
        def avoid(q,c):
            if min(c,q)<n:return -self.near(q,c,True)
            if c==q:return self.B[q-n]
            a,b=sorted((c-n,q-n))
            if (a,b) in self.forced:return -1
            return self.Or((-self.edge.get((a,b),-1),self.B[q-n]))
        for D,z in self.roots:
            for F in product(*[[q for q in patch if self.near(c,q)==1] for c in D]):
                if max(F)<n:continue
                if any(self.near(z,q)==1 and all(avoid(q,c) in M for c in F) for q in used):continue
                self.cl(*[-self.V[c-n] for c in F if c>=n],
                        *[self.And(([self.V[q-n]] if q>=n else [])+[avoid(q,c) for c in F])
                          for q in list(range(n))+[n+t for t in self.T] if self.near(z,q)==1])
                return True
        return False
    def game(self,M):
        k=0;n=self.n
        for (D,z),w in list(self.W.items()):
            if w not in M or (z>=n and self.zero[z-n]):continue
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
        n=self.n
        if s is None:asm=[]
        else:
            lim=[a-b for a,b in zip(s,(2,1,n-7,0))]
            if min(lim)<0:return 'U'
            asm=[self.gates[c,k] for c,k in zip("BJYU",lim)]
        while monotonic()<end:
            self.s.conf_budget(600);v=self.s.solve_limited(assumptions=asm)
            if v is False:return 'U'
            if v is None:continue
            M=set(self.s.get_model());self.count['models']+=1
            used=list(range(n))+[n+t for t in self.T if self.V[t] in M]
            if self.cut(M,used) or self.copcut(M,used) or self.game(M):continue
            return 'R'
        return '?'

# Single independent replay, with no imported lists of prior survivors:
# when b1--y0 is forced present by the seed, a *different* winning reply
# y1 to (x,i,b1) is compulsory. Otherwise keep just the eight vertices.
ss=[(b,j,y,u) for b in range(2,10) for j in range(1,10) for y in range(1,10)
    for u in range(8) if b+j+y+u<=11]
assert len(ss)==330
cases=[(e,t) for e in range(8) for t in (range(8) if e&2 else [None])
       if next(paths6(seed(e,t)),None) is None]
start=monotonic();res={s:[] for s in ss}
print("seed cases",cases,flush=True)
for ix,(e,t) in enumerate(cases):
    J=Test(seed(e,t))
    end=start+278*(ix+1)/len(cases)
    coarse=J.test(None,min(end,monotonic()+7.5))
    vals={}
    for s in sorted(ss,key=lambda s:(-sum(s),s)):
        if coarse=='U' or any(a=='U' and all(v<=w for v,w in zip(s,q)) for q,a in vals.items()):
            v='U'
        else:v=J.test(s,min(end,monotonic()+.40))
        res[s].append(v);vals[s]=v
    print((e,t),"degree bound only:",coarse,"with signature:",Counter(vals.values()),
          "models",J.count["models"],flush=True)
    J.s.delete()
print("Across ALL seeds for ALL signatures:",
      Counter("U" if set(v)=={'U'} else "R" if "R" in v else "?" for v in res.values()))
print("not independently excluded:",[s for s,v in res.items() if set(v)!={'U'}])
print("elapsed",round(monotonic()-start,2))
```
