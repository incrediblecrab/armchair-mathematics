```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache, reduce
from operator import or_
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc

# Independent replay: compute forbidden outside rows by deleting vertex 5
# from each labeled six-vertex path, rather than recognizing five-vertex forests.
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

P5pairs=list(combinations(range(5),2))
bad={}
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    edges={tuple(sorted(e)) for e in zip(p,p[1:])}
    a=sum(1<<j for j,e in enumerate(P5pairs) if e in edges)
    b=sum(1<<j for j in range(5) if (j,5) in edges)
    bad.setdefault(a,set()).add(b)
assert sum(map(len,bad.values()))==360

@lru_cache(None)
def tables(n):
    C=list(combinations_with_replacement(range(n),3))
    ix={c:i for i,c in enumerate(C)}
    arr=np.zeros((n,n,n),dtype=np.int32)
    for i,c in enumerate(C):
        for d in permutations(c):arr[d]=i
    indices=tuple(np.array(z) for z in zip(*C))
    full=(1<<(1<<n))-1
    cols=[(full//((1<<(1<<j))+1))<<(1<<j) for j in range(n)]
    domain=sum(1<<m for m in range(1,1<<n) if not m&8 and m.bit_count()<=10)
    db=[domain&~(cols[a]|cols[b]|cols[c]) for a,b,c in C]
    # Precompute only singleton and doubleton outside patterns.
    masks=[]
    for T in combinations(range(n),5):
        d={}
        for b in range(1,32):
            if b.bit_count()>2:continue
            mm=domain
            for j,v in enumerate(T):mm &= cols[v] if b>>j&1 else ~cols[v]
            d[b]=mm
        masks.append((T,d))
    return C,ix,arr,indices,cols,db,masks

def p6(A,lim=100):
    out=[]
    def visit(P,allow):
        for j in bits(A[P[-1]]&allow):
            if len(P)==5:
                if P[0]<j:
                    out.append(P+(j,))
                    if len(out)==lim:return True
            elif visit(P+(j,),allow&~(A[P[-1]]|1<<j)):return True
    for j in range(len(A)):
        if visit((j,),((1<<len(A))-1)^(1<<j)):break
    return out

class Replay:
    def var(self):
        self.top+=1
        return self.top
    def add(self,*c):
        if 1 not in c:self.s.add_clause(sorted(set(c)-{-1}))
    def mv(self,p,q):return 1 if p==q else self.E[p][q]
    def __init__(self,sig):
        self.s=Solver(name="g4");self.top=1;self.s.add_clause([1])
        self.n=n=4+sum(sig)
        self.C,self.ix,self.arr,self.idx,self.cols,self.db,masks=tables(n)
        self.root=self.ix[0,1,2]
        self.E=E=[[0]*n for _ in range(n)]
        B,J,Y,U=[list(range(4+sum(sig[:a]),4+sum(sig[:a+1]))) for a in range(4)]
        def fix(p,q,val):E[p][q]=E[q][p]=1 if val else -1
        for p in range(n):fix(p,p,False)
        for p,q in combinations(range(4),2):fix(p,q,(p,q) in ((0,1),(1,2)))
        for p in range(4,n):
            fix(3,p,True);fix(0,p,p in Y)
            if p not in Y:fix(1,p,p in J)
            if p in B+U:fix(2,p,p in B)
        for p,q in product(B,U):fix(p,q,True)
        for p in (1,2,B[0]):fix(p,Y[0],False)
        for p,q in combinations(range(n),2):
            if not E[p][q]:E[p][q]=E[q][p]=self.var()
        for row in E:
            vs=[v for v in row if v>1];cap=10-row.count(1)
            if cap<0:self.add()
            elif len(vs)>cap:
                cn=CardEnc.atmost(vs,bound=cap,top_id=self.top);self.top=max(self.top,cn.nv)
                self.s.append_formula(cn.clauses)
        for group in (B[1:],J,Y[1:],U):
            for p,q in combinations(group,2):
                pre=1
                for z in range(n):
                    if z in (p,q) or E[p][z]==E[q][z]:continue
                    a,h=E[p][z],E[q][z]
                    self.add(-pre,-a,h)
                    t=self.var();self.add(-pre,a,h,t);self.add(-pre,-a,-h,t);pre=t
        self.lives={};self.targets={};self.enabled=set();self.outs={};self.cores=set()
        for d in product(*(tuple(q for q in range(n) if self.mv(p,q)!=-1) for p in range(3))):
            i=self.ix[tuple(sorted(d))]
            self.add(*(-self.mv(p,q) for p,q in enumerate(d)),*(self.live(i,w,0) for w in range(3,n)))
        self.fives=[]
        for T,tbl in masks:
            pairs=tuple((a,b,E[a][b]) for a,b in combinations(T,2))
            fixed=sum((e==1)<<k for k,(a,b,e) in enumerate(pairs))
            free=tuple((a,b,e,1<<k) for k,(a,b,e) in enumerate(pairs) if e>1)
            forms={}
            for g,rs in bad.items():
                if g & ~sum(t[3] for t in free)!=fixed:continue
                mm=reduce(or_,(tbl[r] for r in rs),0)
                if mm:forms[g]=mm
            if forms:self.fives.append((fixed,free,forms))
        self.visits=self.pathcuts=0
    def live(self,d,w,k):
        key=d,w,k
        if key not in self.lives:
            near={self.mv(p,w) for p in self.C[d]}
            if 1 in near:self.lives[key]=-1
            else:
                g=self.lives[key]=self.var()
                if k:self.add(-g,self.live(d,w,k-1))
                else:
                    for e in near:self.add(-g,-e)
        return self.lives[key]
    def target(self,t,w,k):
        if (t,w,k) not in self.targets:
            if (t,w) not in self.outs:self.outs[t,w]=self.var() if self.db[t]&self.cols[w] else -1
            vs=[self.outs[t,w]]
            for j in range(self.n):
                e=self.mv(w,j);v=self.live(t,j,k)
                if -1 in (e,v):continue
                if e==1:vs.append(v)
                else:
                    g=self.var();self.add(-g,e);self.add(-g,v);vs.append(g)
            h=self.targets[t,w,k]=self.var();self.add(-h,*vs)
        return self.targets[t,w,k],self.outs[t,w]
    def rules(self,A):
        rr=[]
        for j,a in enumerate(A):
            if a.bit_count()==10:rr.append((tuple(self.E[j][u] for u in bits(a) if self.E[j][u]>1),self.cols[j]))
        for fixed,free,forms in self.fives:
            pattern=fixed+sum(t for a,b,e,t in free if A[a]>>b&1)
            f=forms.get(pattern,0)
            if f:rr.append((tuple(e if pattern&t else -e for a,b,e,t in free),f))
        rr.sort(key=lambda t:len(t[0]))
        blocked=reduce(or_,(f for _,f in rr),0)
        return rr,blocked
    def check(self,A,K):
        n=self.n;N=[a|1<<j for j,a in enumerate(A)]
        L=[tuple(bits(a)) for a in N]
        W=np.array([((1<<n)-1)&~(N[a]|N[b]|N[c]) for a,b,c in self.C],dtype=np.uint32)
        safe=W
        nei=np.zeros(1<<n,dtype=np.uint32)
        for j in range(n):
            m=1<<j;nei[m:2*m]=nei[:m]|N[j]
        rr,blocked=self.rules(A)
        ex=np.array([sum(1<<j for j,c in enumerate(self.cols) if db&~blocked&c) for db in self.db],dtype=np.uint32)
        reps=[];hist=[W]
        for k in range(1,K+1):
            rep=nei[W]|ex
            a=rep[self.arr]
            for i in range(3):
                a=a.swapaxes(0,i)
                a=np.stack([np.bitwise_and.reduce(a[list(v)],axis=0) for v in L]).swapaxes(0,i)
            W=safe&a[self.idx]
            reps.append(rep);hist.append(W)
            if not int(W[self.root])&8:break
        else:return True
        seen=set()
        def prove(d,w,k):
            while k>1 and not(int(hist[k-1][d])>>w&1):k-=1
            if (d,w,k) in seen:return
            seen.add((d,w,k))
            cp=self.C[d];best=None
            for ds in product(*(L[p] for p in cp)):
                t=int(self.arr[ds])
                if int(reps[k-1][t])>>w&1:continue
                inside=N[w]&int(safe[t])
                moves=tuple(sorted({self.mv(a,b) for a,b in zip(cp,ds)}-{1}))
                score=inside.bit_count(),len(moves),t
                if best is None or score<best[0]:best=score,t,inside,moves
                if score[:2]==(0,0):break
            _,t,inside,moves=best
            h,z=self.target(t,w,k-1);v=self.live(d,w,k)
            if (v,h,moves) not in self.enabled:
                self.enabled.add((v,h,moves));self.add(-v,h,*(-e for e in moves))
            if z!=-1:
                left=self.db[t]&self.cols[w];pref=[];used=[]
                for c,f in rr:
                    if left&f:
                        pref.append(left);used.append((c,f));left &= ~f
                        if not left:break
                assert not left
                remain=self.db[t]&self.cols[w];core=set()
                for before,(c,f) in zip(reversed(pref),reversed(used)):
                    if before&remain:core.update(c);remain &= ~f
                assert not remain
                cc=tuple(sorted(core))
                if (z,cc) not in self.cores:
                    self.cores.add((z,cc));self.add(-z,*(-e for e in cc))
            for j in bits(inside):
                assert k>1
                prove(t,j,k-1)
        prove(self.root,3,k)
        return False
    def solve(self,k,deadline):
        requirement=self.live(self.root,3,k)
        while time.monotonic()<deadline:
            self.s.conf_budget(20000)
            sat=self.s.solve_limited(assumptions=[requirement])
            if sat is None:continue
            if not sat:return False,None
            M={z for z in self.s.get_model() if z>0}
            A=[sum(1<<j for j,e in enumerate(row) if e in M) for row in self.E]
            pp=p6(A)
            if pp:
                self.pathcuts+=len(pp)
                for P in pp:
                    self.add(*(-self.E[a][b] if j==i+1 else self.E[a][b]
                               for i,a in enumerate(P) for j,b in enumerate(P) if i<j))
            else:
                self.visits+=1
                if k==1 or self.check(A,k):return True,A
        return None,None

S=sorted((s for s in product(range(2,9),range(1,8),range(1,8),range(7))
          if sum(s)<=10),key=lambda s:(sum(s),s))
assert len(S)==210
start=time.monotonic()
stats=Counter();unresolved=[];four=[];tot=Counter();r3=[]
for i,s in enumerate(S,1):
    if time.monotonic()-start>244:break
    p=Replay(s)
    for k in range(1,5):
        status,A=p.solve(k,min(start+250,time.monotonic()+7.5))
        stats[sum(s),k,status]+=1
        if status is None:unresolved.append((s,k));break
        if not status:break
        if k==3:r3.append((s,A))
        if k==4:four.append((s,A))
    tot.update(visits=p.visits,pathcuts=p.pathcuts,explanations=len(p.cores),links=len(p.enabled))
    p.s.delete()
    if i%35==0:print("completed",i,"seconds",round(time.monotonic()-start,1),flush=True)
print("All signatures tested directly, independent exits, by (deg, horizon, SAT):",sorted(stats.items(),key=str))
print("Unresolved:",unresolved,"three-round witnesses:",r3,"four-round:",four)
print("Replay totals:",tot)
```
