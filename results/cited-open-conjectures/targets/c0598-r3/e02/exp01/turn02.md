```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def bitmap(it):
    return sum(1<<i for i in it)

def make_anchor(h):
    rows=[(i,(i+2)%5) for i in range(5) for _ in range(1+(i<h))]
    rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
    A=[bitmap(j for j,z in enumerate(rows) if i in z) for i in range(5)]
    return rows,A

def autos(rows,ts):
    result=set()
    idx={t:i for i,t in enumerate(ts)}
    for shift,sign in product(range(5),(1,-1)):
        imgs=[tuple(sorted((shift+sign*v)%5 for v in z)) for z in rows]
        keys=set(imgs)
        bins=[[j for j,z in enumerate(rows) if tuple(sorted(z))==k] for k in keys]
        olds=[[j for j,z in enumerate(imgs) if z==k] for k in keys]
        if any(len(x)!=len(y) for x,y in zip(olds,bins)): continue
        for perm in product(*(permutations(x) for x in bins)):
            f=dict(p for a,b in zip(olds,perm) for p in zip(a,b))
            result.add(tuple(idx[bitmap(f[j] for j in bits(t))] for t in ts))
    return sorted(result)

def paths(adj,live,limit):
    def rec(v,free,p):
        cand=adj[v]&free
        if len(p)==5:
            for w in bits(cand): yield p+(w,)
        else:
            nxt=free&~adj[v]
            for w in bits(cand):
                yield from rec(w,nxt,p+(w,))
    seen=0
    for v in bits(live):
        for p in rec(v,live^(1<<v),(v,)):
            if p[0]<p[-1]:
                yield p
                seen+=1
                if seen==limit: return

class Search:
    def __init__(self,h,lo,hi):
        self.h,self.lo,self.hi=h,lo,hi
        rows,A=make_anchor(h)
        d=len(rows)
        self.A=A
        self.ts=ts=A+[s for k in ((3,2) if lo else (3,)) for z in combinations(range(d),k)
                      if (s:=bitmap(z)) not in A]
        self.g=sum(t.bit_count()==3 for t in ts)
        self.m=m=len(ts)
        self.full=(1<<m)-1
        self.sym=autos(rows,ts)
        self.s=Solver(name="g4",bootstrap_with=[[a+1] for a in range(5)])
        self.nvar=m
        self.count=Counter()
        self.cuts=set()
        self.conf=[0]*m
        self.modules=set()
        self.v=[]; self.typ=[]; self.grp=[]
        for i,t in enumerate(ts):
            first=len(self.v)
            self.v.extend([t] if i<self.g else [t|(1<<(d+j)) for j in range(lo)])
            self.typ.extend([i]*(len(self.v)-first))
            self.grp.append(((1<<(len(self.v)-first))-1)<<first)
        self.adj=[bitmap(j for j,y in enumerate(self.v) if not x&y) for x in self.v]
        self.touch=[bitmap(j for j,y in enumerate(ts) if x&y and i!=j) for i,x in enumerate(ts)]
        self.move=[(1<<i)|bitmap(j for j,y in enumerate(ts)
                   if not x&y and (i<self.g or j<self.g or hi>=2))
                   for i,x in enumerate(ts)]
        @lru_cache(None)
        def pair(s,t,e):
            nb=[(self.adj[i]&31)|(((s>>i)&1)<<5)|(((t>>i)&1)<<6) for i in range(5)]
            nb.extend([s|(e<<6),t|(e<<5)])
            return next(paths(nb,127,1),None)
        for i,j in combinations(range(5,m),2):
            if self.conf[i]>>j&1: continue
            vi=next(bits(self.grp[i]))
            for vj in list(bits(self.grp[j]))[:2]:
                p=pair(self.adj[vi]&31,self.adj[vj]&31,int(not self.v[vi]&self.v[vj]))
                if p:
                    self.cut(tuple([*range(5),vi,vj][q] for q in p))
                    break
        for a,b,c in combinations(range(self.g),3):
            if (self.conf[a]>>b|self.conf[a]>>c|self.conf[b]>>c)&1: continue
            if hi>=2 and ts[a]&ts[b]&ts[c]: continue
            R=self.touch[a]&self.touch[b]&self.touch[c]
            if R&31: continue
            R &= ~(self.conf[a]|self.conf[b]|self.conf[c])
            self.s.add_clause([-i-1 for i in (a,b,c) if i>=5]+[r+1 for r in bits(R)])
            self.count['dom clauses']+=1

    def cut(self,p):
        V=[self.v[i] for i in p]
        assert len(set(V))==6 and all((not V[i]&V[j])==(j==i+1) for i,j in combinations(range(6),2))
        supp={self.typ[v] for v in p if self.typ[v]>=5}
        for f in self.sym:
            q=tuple(sorted(f[i] for i in supp))
            if q in self.cuts: continue
            self.cuts.add(q)
            self.s.add_clause([-i-1 for i in q])
            if len(q)==2:
                a,b=q
                self.conf[a]|=1<<b
                self.conf[b]|=1<<a
        return tuple(sorted(supp))

    def fixed(self,a,b,sel):
        # Cops a,b stay put; a mobile ground cop may move among selected
        # ground vertices. Anonymous identities need not be tracked here.
        R=self.touch[a]&self.touch[b]&sel
        C=list(bits(sel&((1<<self.g)-1)))
        T={c:R&self.touch[c] for c in C}
        E={c:[d for d in C if (self.move[c]>>d)&1] for c in C}
        while all(T.values()):
            reply={}
            for c,S in T.items():
                z=0
                for r in bits(S): z|=self.move[r]
                reply[c]=z
            U=T.copy()
            for c in C:
                for d in E[c]: U[c]&=reply[d]
            if U==T: return False
            T=U
        return True

    def module(self,a,b):
        # Necessary evasion constraints for the restricted game, conditional
        # on BOTH guards being present. Other traces can still be added.
        self.modules.add((a,b))
        gate=[-i-1 for i in (a,b) if i>=5]
        ok=self.full&~(self.conf[a]|self.conf[b])
        R=self.touch[a]&self.touch[b]&ok
        C=list(bits(ok&((1<<self.g)-1)))
        def var():
            self.nvar+=1
            return self.nvar
        T={}; J={}
        for c in C:
            S=R&self.touch[c]&~self.conf[c]
            T[c]={r:var() for r in bits(S)}
            self.s.add_clause(gate+[-c-1]+list(T[c].values()))
            for r,t in T[c].items():
                self.s.add_clause([-t,r+1])
            J[c]={}
            for r in bits(R):
                targets=[T[c][z] for z in bits(S&self.move[r])]
                if len(targets)==1: j=targets[0]
                elif targets:
                    j=var()
                    self.s.add_clause([-j]+targets)
                else: j=0
                J[c][r]=j
        for c in C:
            for d in C:
                if d==c or self.ts[c]&self.ts[d] or self.conf[c]>>d&1: continue
                for r,t in T[c].items():
                    j=J[d][r]
                    self.s.add_clause([-t,-d-1]+([j] if j else []))
        self.count['guard modules']+=1

    def run(self,seconds):
        start=monotonic()
        while monotonic()-start<seconds:
            if not self.s.solve(): return 'EXHAUSTED'
            M=self.s.get_model()
            sel=bitmap(x-1 for x in M if 0<x<=self.m)
            ids=list(bits(sel))
            live=0
            for i in ids: live|=self.grp[i]
            self.count['models']+=1
            found=False
            for p in paths(self.adj,live,96):
                self.cut(p)
                found=True
            if found: continue
            cs=list(bits(sel&((1<<self.g)-1)))
            pairs=[(a,b) for a,b in combinations(cs,2) if not self.ts[a]&self.ts[b]]
            pairs.sort(key=lambda t:(sum(i>=5 for i in t),(self.touch[t[0]]&self.touch[t[1]]&sel).bit_count()))
            for a,b in pairs:
                if (a,b) not in self.modules and self.fixed(a,b,sel):
                    self.module(a,b)
                    break
            else:
                return ('UNRESOLVED', [self.ts[i] for i in ids])
        return 'TIME_SLICE'

def show(h,lo,hi,sec):
    t=monotonic()
    P=Search(h,lo,hi)
    ans=P.run(sec)
    print((h,lo,hi),ans,dict(P.count),'paths by support size',dict(Counter(map(len,P.cuts))),
          'seconds',round(monotonic()-t,2),flush=True)
    P.s.delete()
'''
f=Path('c5_triple_trace_experiment_v2.py')
if not f.exists():
    f.write_text(src)
else:
    assert f.read_text()==src
exec(src)
for h in (2,1,0):
    for lo,hi in ((0,0),(1,1),(2,14)):
        show(h,lo,hi,16)
```
