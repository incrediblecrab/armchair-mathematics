```python
from itertools import combinations, product, permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def ids(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n^=b

def bm(I):
    return sum(1<<i for i in I)

def path6(N,S,limit=1):
    def dfs(v,F,p):
        c=F&N[v]
        if len(p)==5:
            for w in ids(c): yield p+(w,)
        else:
            for w in ids(c): yield from dfs(w,F&~N[v],p+(w,))
    seen=0
    for v in ids(S):
        for p in dfs(v,S^(1<<v),(v,)):
            if p[0]<p[-1]:
                yield p
                seen+=1
                if seen==limit: return

class Job:
    def __init__(self,h,lo,hi):
        self.lo,self.hi=lo,hi
        rows=[(i,(i+2)%5) for i in range(5) for _ in range(1+(i<h))]
        rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
        d=len(rows)
        A=[bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
        T=self.T=A+[s for k in ((3,2) if lo else (3,)) for z in combinations(range(d),k)
                    if (s:=bm(z)) not in A]
        self.g=g=sum(t.bit_count()==3 for t in T)
        self.m=m=len(T); self.U=(1<<m)-1
        idx={s:i for i,s in enumerate(T)}
        sym=set()
        for shift,sign in product(range(5),(1,-1)):
            im=[tuple(sorted((shift+sign*v)%5 for v in z)) for z in rows]
            keys=sorted(set(im))
            p=[[j for j,z in enumerate(rows) if tuple(sorted(z))==k] for k in keys]
            q=[[j for j,z in enumerate(im) if z==k] for k in keys]
            if any(len(x)!=len(y) for x,y in zip(p,q)): continue
            for pp in product(*(permutations(x) for x in p)):
                f=dict(pair for x,y in zip(q,pp) for pair in zip(x,y))
                sym.add(tuple(idx[bm(f[j] for j in ids(t))] for t in T))
        self.sym=sorted(sym)
        self.v=[]; self.typ=[]; self.grp=[]
        for i,t in enumerate(T):
            z=len(self.v)
            self.v.extend([t] if i<g else [t|1<<(d+j) for j in range(lo)])
            self.typ.extend([i]*(len(self.v)-z))
            self.grp.append(((1<<(len(self.v)-z))-1)<<z)
        V=self.v
        self.N=[bm(j for j,y in enumerate(V) if not x&y) for x in V]
        self.conf=[0]*m
        self.cuts=set(); self.mods=set(); self.cnt=Counter()
        self.s=Solver(name="g4",bootstrap_with=[[a+1] for a in range(5)])
        self.nvar=m
        @lru_cache(None)
        def pair(s,t,e):
            n=[(self.N[i]&31)|(((s>>i)&1)<<5)|(((t>>i)&1)<<6) for i in range(5)]
            return next(path6(n+[s|(e<<6),t|(e<<5)],127),None)
        for i,j in combinations(range(5,m),2):
            if self.conf[i]>>j&1: continue
            v=next(ids(self.grp[i]))
            for w in list(ids(self.grp[j]))[:2]:
                p=pair(self.N[v]&31,self.N[w]&31,int(not V[v]&V[w]))
                if p:
                    self.cut(tuple([*range(5),v,w][q] for q in p)); break
        cv=self.cv=[t if i<g else t|1<<d for i,t in enumerate(T)]
        rv=cv+([t|2<<d for t in T[g:]] if hi>=2 else [])
        self.rt=list(range(m))+(list(range(g,m)) if hi>=2 else [])
        self.safe=[bm(j for j,y in enumerate(rv) if x!=y and x&y) for x in cv]
        self.ce=[bm(j for j,y in enumerate(cv) if x==y or not x&y) for x in cv]
        self.re=[(1<<i)|bm(j for j,y in enumerate(rv) if not x&y or
                           (i>=m and j>=m and hi>=3 and not T[self.rt[i]]&T[self.rt[j]]))
                 for i,x in enumerate(rv)]
        for a,b,c in combinations(range(g),3):
            if (self.conf[a]>>b|self.conf[a]>>c|self.conf[b]>>c)&1: continue
            if hi>=2 and T[a]&T[b]&T[c]: continue
            R=self.safe[a]&self.safe[b]&self.safe[c]&self.U
            if R&31: continue
            R &= ~(self.conf[a]|self.conf[b]|self.conf[c])
            self.s.add_clause([-i-1 for i in (a,b,c) if i>=5]+[r+1 for r in ids(R)])
        self.orcache={}
    def cut(self,p):
        V=[self.v[i] for i in p]
        assert len(set(V))==6 and all((not V[i]&V[j])==(j==i+1) for i,j in combinations(range(6),2))
        supp=tuple(sorted({self.typ[v] for v in p if self.typ[v]>=5}))
        if supp in self.cuts: return
        for f in self.sym:
            q=tuple(sorted(f[i] for i in supp))
            if q in self.cuts: continue
            self.cuts.add(q)
            self.s.add_clause([-i-1 for i in q])
            if len(q)==2:
                a,b=q
                self.conf[a]|=1<<b; self.conf[b]|=1<<a
    def exp(self,S):
        return S|((S>>self.g)<<self.m if self.hi>=2 else 0)
    def dil(self,S):
        z=0
        for j in ids(S): z|=self.re[j]
        return z
    def comps(self,S):
        while S:
            k=S&-S
            while (l:=k|(S&self.dil(k)))!=k: k=l
            yield k
            S^=k
    def cwin(self,a,b,sel):
        C=list(ids(sel))
        E={c:list(ids(self.ce[c]&sel)) for c in C}
        for K in self.comps(self.safe[a]&self.safe[b]&self.exp(sel)):
            if K.bit_count()==1: continue
            T={c:K&self.safe[c] for c in C}
            while all(T.values()):
                J={c:self.dil(v) for c,v in T.items()}
                U=T.copy()
                for c in C:
                    for q in E[c]: U[c]&=J[q]
                if U==T: return False
                T=U
        return True
    def var(self):
        self.nvar+=1
        return self.nvar
    def OR(self,L):
        q=tuple(sorted(set(L)))
        if not q: return 0
        if len(q)==1: return q[0]
        if q not in self.orcache:
            z=self.var()
            self.s.add_clause([-z,*q]); self.orcache[q]=z
        return self.orcache[q]
    def module(self,a,b):
        self.mods.add((a,b))
        gate=[-i-1 for i in (a,b) if i>=5]
        ok=self.U&~(self.conf[a]|self.conf[b])
        R=self.safe[a]&self.safe[b]&self.exp(ok)
        roots={r:self.var() for r in ids(R)}
        self.s.add_clause(gate+list(roots.values()))
        for r,z in roots.items(): self.s.add_clause([-z,self.rt[r]+1])
        for x,y in combinations(roots.values(),2): self.s.add_clause([-x,-y])
        reach=roots
        for _ in range(4):
            nxt={}
            for r in ids(R):
                z=self.var(); nxt[r]=z
                self.s.add_clause([-z,self.rt[r]+1])
                self.s.add_clause([-z]+[reach[q] for q in ids(R&self.re[r])])
            reach=nxt
        C=list(ids(ok)); D={}; J={}
        for c in C:
            S=R&self.safe[c]&self.exp(ok&~self.conf[c])
            D[c]={r:self.var() for r in ids(S)}
            self.s.add_clause(gate+[-c-1]+list(D[c].values()))
            for r,t in D[c].items():
                self.s.add_clause([-t,reach[r]])
                self.s.add_clause([-t]+[self.rt[q]+1 for q in ids(R&self.re[r]&~(1<<r))])
            J[c]={r:self.OR([D[c][q] for q in ids(S&self.re[r])]) for r in ids(R)}
        for c in C:
            for d in ids(self.ce[c]&ok&~(1<<c)&~self.conf[c]):
                for r,t in D[c].items():
                    j=J[d][r]
                    self.s.add_clause([-t,-d-1]+([j] if j else []))
    def run(self,sec):
        start=monotonic()
        while monotonic()-start<sec:
            if not self.s.solve(): return 'EXHAUSTED'
            sel=bm(x-1 for x in self.s.get_model() if 0<x<=self.m)
            live=0
            for i in ids(sel): live|=self.grp[i]
            self.cnt['models']+=1
            L=list(path6(self.N,live,72))
            if L:
                for p in L: self.cut(p)
                continue
            pairs=[(a,b) for a,b in combinations(ids(sel&((1<<self.g)-1)),2)
                   if not self.T[a]&self.T[b] and (a,b) not in self.mods]
            pairs.sort(key=lambda t:(sum(i>=5 for i in t),
                       (self.safe[t[0]]&self.safe[t[1]]&self.exp(sel)).bit_count()))
            for a,b in pairs:
                if self.cwin(a,b,sel):
                    self.module(a,b); break
            else:
                return ('UNRESOLVED',[self.T[i] for i in ids(sel)])
        return 'TIME_SLICE'

for h in (2,1,0):
    for lo,hi in ((0,0),(1,1),(2,14)):
        t=monotonic()
        j=Job(h,lo,hi)
        ans=j.run(19)
        print((h,lo,hi),ans,dict(j.cnt),'modules',len(j.mods),'path cuts',
              dict(Counter(map(len,j.cuts))),'sec',round(monotonic()-t,2),flush=True)
        j.s.delete()
        del j
```
