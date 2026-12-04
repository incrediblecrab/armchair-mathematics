```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def ids(n):
    while n:
        b=n&-n
        yield b.bit_length()-1
        n^=b

def bm(it):
    return sum(1<<i for i in it)

def path(N,S):
    def rec(v,F,k):
        X=N[v]&F
        if k==5:
            return (next(ids(X)),) if X else None
        for w in ids(X):
            p=rec(w,F&~N[v],k+1)
            if p is not None: return (w,)+p
    for v in ids(S):
        p=rec(v,S^(1<<v),1)
        if p is not None: return (v,)+p

class Job:
    def __init__(self,h,lo,hi):
        self.lo,self.hi=lo,hi
        rows=[(i,(i+2)%5) for i in range(5) for _ in range(1+(i<h))]
        rows += [(i,) for i in range(5) if sum(i in z for z in rows)==2]
        d=len(rows)
        A=[bm(j for j,z in enumerate(rows) if i in z) for i in range(5)]
        T=self.T=A+[s for k in ((3,2) if lo else (3,)) for z in combinations(range(d),k)
                    if (s:=bm(z)) not in A]
        self.g=sum(x.bit_count()==3 for x in T)
        m=len(T); self.U=(1<<m)-1
        self.v=[]; self.typ=[]; self.grp=[]
        for i,t in enumerate(T):
            z=len(self.v)
            self.v.extend([t] if i<self.g else [t|1<<(d+j) for j in range(lo)])
            self.typ.extend([i]*(len(self.v)-z))
            self.grp.append(((1<<(len(self.v)-z))-1)<<z)
        V=self.v
        self.N=[bm(j for j,y in enumerate(V) if not x&y) for x in V]
        self.ad=[bm(j for j,y in enumerate(T) if not x&y and
                    (hi>=2 or min(i,j)<self.g)) for i,x in enumerate(T)]
        self.non=[self.U&~((1<<i)|a) for i,a in enumerate(self.ad)]
        self.s=Solver(name="g4",bootstrap_with=[[i+1] for i in range(5)])
        self.nvar=m
        self.cnt=Counter()
        self.cuts=set(); self.state={}; self.starts=set()
        @lru_cache(None)
        def pair(s,t,e):
            n=[(self.N[i]&31)|(((s>>i)&1)<<5)|(((t>>i)&1)<<6) for i in range(5)]
            return path(n+[s|(e<<6),t|(e<<5)],127)
        for i,j in combinations(range(5,m),2):
            v=next(ids(self.grp[i]))
            for w in list(ids(self.grp[j]))[:2]:
                p=pair(self.N[v]&31,self.N[w]&31,int(not V[v]&V[w]))
                if p:
                    self.cut(tuple([*range(5),v,w][q] for q in p)); break
    def cut(self,p):
        v=[self.v[i] for i in p]
        assert len(set(v))==6 and all((not v[i]&v[j])==(j==i+1)
                                      for i,j in combinations(range(6),2))
        supp=tuple(sorted({self.typ[v] for v in p if self.typ[v]>=5}))
        if supp not in self.cuts:
            self.cuts.add(supp); self.s.add_clause([-i-1 for i in supp])
    def dil(self,S):
        R=S
        for r in ids(S): R|=self.ad[r]
        return R
    def safe(self,C):
        a,b,c=C
        return self.non[a]&self.non[b]&self.non[c]
    def var(self,C,r):
        key=(C,r)
        if key not in self.state:
            self.nvar+=1
            self.state[key]=self.nvar
            self.s.add_clause([-self.nvar,r+1])
        return self.state[key]
    def game(self,sel):
        T=self.T
        G=list(ids(sel&((1<<self.g)-1)))
        C=[q for q in combinations(G,3) if self.hi<2 or not (T[q[0]]&T[q[1]]&T[q[2]])]
        C.sort(key=lambda q:(sum(x>=5 for x in q),(self.safe(q)&sel).bit_count(),q))
        R={q:self.safe(q)&sel for q in C}
        why={}
        def explain(q):
            active=[(q,r) for r in ids(self.safe(q)&sel)]
            done=set()
            while active:
                key=active.pop()
                if key in done: continue
                done.add(key)
                c,r=key
                d,B,required,kind=why[key]
                clause=[-self.var(c,r)] + [-i-1 for i in required if i>=5]
                if kind=='step':
                    Q=(self.ad[r]|(1<<r))&self.safe(d)
                else:
                    K=B
                    pair=kind
                    region=self.non[pair[0]]&self.non[pair[1]]
                    boundary=self.dil(K)&region&~K
                    assert not boundary&sel
                    clause += [z+1 for z in ids(boundary)]
                    Q=K&self.safe(d) if d is not None else 0
                for z in ids(Q):
                    clause.append(self.var(d,z))
                    if sel>>z&1:
                        assert (d,z) in why
                        active.append((d,z))
                self.s.add_clause(clause)
            if q not in self.starts:
                self.starts.add(q)
                self.s.add_clause([-i-1 for i in q if i>=5]+[self.var(q,r) for r in ids(self.safe(q))])
            self.cnt['proof states']+=len(done)
            return True
        for q in C:
            if not R[q]: return explain(q)
        bypair={}
        for q in C:
            for a,b in combinations(q,2):
                bypair.setdefault((a,b),[]).append(q)
        comp={}
        for a,b in bypair:
            if T[a]&T[b]: continue
            S=self.non[a]&self.non[b]&sel
            Klist=[]
            while S:
                K=S&-S
                while (L:=K|(S&self.dil(K)))!=K: K=L
                S^=K; Klist.append(K)
            comp[a,b]=Klist
        E={}
        for q in C:
            dest=set()
            for a,b in combinations(q,2):
                u=next(i for i in q if i!=a and i!=b)
                for d in bypair[a,b]:
                    v=next(i for i in d if i!=a and i!=b)
                    if not T[u]&T[v]: dest.add(d)
            E[q]=sorted(dest)
        while True:
            changed=False
            for pair,Ks in comp.items():
                group=bypair[pair]
                for K in Ks:
                    if K.bit_count()==1:
                        d=None
                    else:
                        d=next((d for d in group if not R[d]&K),None)
                        if d is None: continue
                    for q in group:
                        bad=K&R[q]
                        if not bad: continue
                        R[q]^=bad
                        for r in ids(bad): why[q,r]=(d,K,d or (),pair)
                        changed=True
                        if not R[q]: return explain(q)
            for q in C:
                for d in E[q]:
                    bad=R[q]&~self.dil(R[d])
                    if bad:
                        R[q]^=bad
                        for r in ids(bad): why[q,r]=(d,0,d,'step')
                        changed=True
                        if not R[q]: return explain(q)
            if not changed: break
        # Simultaneous moves are not replaced by sequential moves:
        # only build their larger move relation if the cheap moves stall.
        from itertools import permutations
        perm={d:list(permutations(d)) for d in C}
        for q in C:
            for d in C:
                if d==q or not any(all(x==y or not T[x]&T[y] for x,y in zip(q,p))
                                   for p in perm[d]): continue
                bad=R[q]&~self.dil(R[d])
                if bad:
                    R[q]^=bad
                    for r in ids(bad): why[q,r]=(d,0,d,'step')
                    if not R[q]: return explain(q)
        # Repeated synchronous attractor for the remaining small instances.
        E={q:[d for d in C if d!=q and any(all(x==y or not T[x]&T[y] for x,y in zip(q,p))
                                             for p in perm[d])] for q in C}
        while True:
            changed=False
            for q in C:
                for d in E[q]:
                    bad=R[q]&~self.dil(R[d])
                    if bad:
                        R[q]^=bad; changed=True
                        for r in ids(bad): why[q,r]=(d,0,d,'step')
                        if not R[q]: return explain(q)
            if not changed: break
        return False

    def go(self,sec):
        start=monotonic()
        while monotonic()-start<sec:
            if not self.s.solve(): return 'EXHAUSTED'
            sel=bm(x-1 for x in self.s.get_model() if 0<x<=len(self.T))
            self.cnt['models']+=1
            mask=0
            for i in ids(sel): mask|=self.grp[i]
            w=path(self.N,mask)
            if w:
                self.cut(w); continue
            self.cnt['games']+=1
            if not self.game(sel): return ('RESIDUAL',[self.T[i] for i in ids(sel)])
        return 'TIME_SLICE'

for h in (2,1,0):
    for lo,hi in ((0,0),(1,1),(2,14)):
        J=Job(h,lo,hi)
        ans=J.go(22)
        print((h,lo,hi),ans,dict(J.cnt),'path cuts',len(J.cuts),'SAT states',len(J.state),flush=True)
        J.s.delete()
``
