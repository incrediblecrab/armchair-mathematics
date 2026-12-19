```python
from itertools import product
from collections import Counter
import time, base64, zlib

src=r'''
import time
from itertools import combinations,combinations_with_replacement,product,permutations
from pysat.solvers import Solver
from pysat.card import CardEnc
from functools import reduce
from operator import or_
import numpy as np

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

def p6(A,limit=96):
    out=[]
    def visit(P,allow):
        for j in bits(A[P[-1]]&allow):
            if len(P)==5:
                if P[0]<j:
                    out.append(P+(j,))
                    if len(out)==limit:return True
            elif visit(P+(j,),allow&~(A[P[-1]]|1<<j)):return True
    for j in range(len(A)):
        if visit((j,),((1<<len(A))-1)^(1<<j)):break
    return out

class Search:
    def var(self):
        self.top+=1
        return self.top
    def add(self,*c):
        if 1 in c:return
        z=set(c)-{-1}
        if not any(-a in z for a in z):self.s.add_clause(sorted(z))
    def mv(self,p,q):return 1 if p==q else self.E[p][q]
    def __init__(self,sig):
        self.s=Solver(name="g4");self.top=1;self.s.add_clause([1])
        self.n=n=4+sum(sig)
        B,J,Y,U=[list(range(4+sum(sig[:k]),4+sum(sig[:k+1]))) for k in range(4)]
        self.E=E=[[0]*n for _ in range(n)]
        def fix(p,q,val):E[p][q]=E[q][p]=1 if val else -1
        for p in range(n):fix(p,p,False)
        for p,q in combinations(range(4),2):fix(p,q,(p,q) in ((0,1),(1,2)))
        for p in range(4,n):
            fix(3,p,True)
            fix(0,p,p in Y)
            if p not in Y:fix(1,p,p in J)
            if p in B+U:fix(2,p,p in B)
        for p,q in product(B,U):fix(p,q,True)
        for p in (1,2,B[0]):fix(p,Y[0],False)
        for p,q in combinations(range(n),2):
            if not E[p][q]:E[p][q]=E[q][p]=self.var()
        for row in E:
            vs=[e for e in row if e>1];cap=10-row.count(1)
            if cap<0:self.add()
            elif len(vs)>cap:
                cn=CardEnc.atmost(vs,bound=cap,top_id=self.top)
                self.top=max(cn.nv,self.top)
                self.s.append_formula(cn.clauses)
        for group in (B[1:],J,Y[1:],U):
            for p,q in combinations(group,2):
                pre=1
                for z in range(n):
                    if z in (p,q) or E[p][z]==E[q][z]:continue
                    a,h=E[p][z],E[q][z]
                    self.add(-pre,-a,h)
                    t=self.var()
                    self.add(-pre,a,h,t);self.add(-pre,-a,-h,t);pre=t
        cyc=(0,1,2,B[0],3,Y[0])
        for z in set(range(n))-set(cyc):
            for k in range(6):
                for ones in ({k},{k,(k+1)%6}):
                    self.add(*(-E[z][p] if h in ones else E[z][p] for h,p in enumerate(cyc)))
        self.C=C=list(combinations_with_replacement(range(n),3))
        self.ix=ix={c:j for j,c in enumerate(C)};self.root=ix[0,1,2]
        self.arr=arr=np.empty((n,n,n),dtype=np.int32)
        for k,c in enumerate(C):
            for d in set(permutations(c)):arr[d]=k
        self.indices=tuple(np.array(z) for z in zip(*C))
        self.state={};self.targets={};self.learned=set();self.links=set()
        self.add(self.live(self.root,3))
        for d in product(*(tuple(q for q in range(n) if self.mv(p,q)!=-1) for p in range(3))):
            i=ix[tuple(sorted(d))]
            self.add(*(-self.mv(p,q) for p,q in enumerate(d)),*(self.live(i,w) for w in range(3,n)))
        allm=(1<<(1<<n))-1
        self.col=[(allm//((1<<(1<<j))+1))<<(1<<j) for j in range(n)]
        self.domain=allm & ~self.col[3] & ~1
        for mask in range(1<<n):
            if mask.bit_count()>10:self.domain &= ~(1<<mask)
        self.Dbase=[self.domain & ~reduce(or_,(self.col[p] for p in c)) for c in C]
        self.fives=[]
        for T in combinations(range(n),5):
            S=sum(1<<j for j in T);pats={}
            for count in (1,2):
                for z in combinations(T,count):
                    t=sum(1<<j for j in z);mask=self.domain
                    for j in T:mask &= self.col[j] if t>>j&1 else ~self.col[j]
                    pats[t]=mask
            self.fives.append((T,S,pats,tuple((a,b,E[a][b]) for a,b in combinations(T,2) if E[a][b]>1)))
        self.nmodels=self.npatch=self.ncuts=0;self.hist={}
    def live(self,d,w):
        k=d,w
        if k not in self.state:
            near={self.mv(p,w) for p in self.C[d]}
            if 1 in near:self.state[k]=-1
            else:
                g=self.state[k]=self.var()
                for e in near:self.add(-g,-e)
        return self.state[k]
    def target(self,d,w):
        key=(d,w)
        if key not in self.targets:
            h=self.var()
            out=self.var() if self.Dbase[d]&self.col[w] else -1
            opts=[out]
            for j in range(self.n):
                e=self.mv(w,j);v=self.live(d,j)
                if -1 in (e,v):continue
                if e==1:opts.append(v)
                else:
                    g=self.var();self.add(-g,e);self.add(-g,v);opts.append(g)
            self.add(-h,*opts);self.targets[key]=(h,out)
        return self.targets[key]
    def rows(self,A):
        E=self.E;rules=[]
        for j,a in enumerate(A):
            if a.bit_count()==10:rules.append((tuple(E[j][u] for u in bits(a) if E[j][u]>1),self.col[j]))
        for T,S,pats,vs in self.fives:
            ds=[(A[j]&S).bit_count() for j in T]
            if max(ds)>2:continue
            ends=[j for j,d in zip(T,ds) if d==1]
            if len(ends)==2 and ds.count(0)<=1:
                reach=1<<ends[0]
                for _ in range(4):reach |= reduce(or_,(A[j]&S for j in bits(reach)),0)
                iso=S&~reach
                if iso.bit_count()!=ds.count(0):continue
                ts=[iso | (1<<j) for j in ends]
            elif len(ends)==4 and ds.count(2)==1:
                mid=T[ds.index(2)]
                ts=[(1<<a)|(1<<b) for a in bits(A[mid]&S) for b in bits(S&~(A[mid]|1<<mid))]
            else:continue
            mask=reduce(or_,(pats[t] for t in ts),0)
            if mask:rules.append((tuple(e if A[a]>>b&1 else -e for a,b,e in vs),mask))
        rules.sort(key=lambda t:len(t[0]))
        allowed=self.domain
        for _,f in rules:allowed &= ~f
        return allowed,rules
    def obstruction(self,domain,rules):
        used=[];pref=[domain]
        for c,mask in rules:
            if pref[-1]&mask:
                used.append((c,mask));pref.append(pref[-1]&~mask)
                if not pref[-1]:break
        assert not pref[-1]
        suffix=domain;keep=set()
        for k in reversed(range(len(used))):
            c,mask=used[k]
            if pref[k]&suffix:keep.update(c);suffix &= ~mask
        return tuple(sorted(keep))
    def refine(self,A):
        n=self.n;C=self.C
        full=(1<<n)-1
        N=[a|1<<j for j,a in enumerate(A)]
        L=[list(bits(m)) for m in N]
        rows,rules=self.rows(A)
        ex=np.array([sum(1<<w for w in range(n) if b&rows&self.col[w]) for b in self.Dbase],dtype=np.uint32)
        safe=np.array([full&~(N[a]|N[b]|N[c]) for a,b,c in C],dtype=np.uint32)
        nei=np.zeros(1<<n,dtype=np.uint32)
        # Fill by doubling instead of looping over 2^n scalar entries.
        for j in range(n):
            i=1<<j;nei[i:2*i]=nei[:i]|N[j]
        W=safe;history=[W];reps=[]
        while True:
            rep=nei[W]|ex
            ar=rep[self.arr]
            for axis in range(3):
                ar=ar.swapaxes(0,axis)
                ar=np.stack([np.bitwise_and.reduce(ar[v],axis=0) for v in L]).swapaxes(0,axis)
            V=safe&ar[self.indices]
            if int(V[self.root])&8 and np.array_equal(V,W):return True
            reps.append(rep);history.append(V)
            if not(int(V[self.root])&8):break
            W=V
        depth=len(reps);self.hist[depth]=self.hist.get(depth,0)+1
        seen=set()
        def prove(d,w,k):
            if (d,w) in seen:return
            seen.add((d,w))
            while k>1 and not(int(history[k-1][d])>>w&1):k-=1
            cp=C[d];best=None
            for move in product(*(L[p] for p in cp)):
                t=int(self.arr[move])
                if int(reps[k-1][t])>>w&1:continue
                inside=N[w]&int(safe[t])
                moves=tuple(sorted({self.mv(a,b) for a,b in zip(cp,move)}-{1}))
                score=inside.bit_count(),len(moves),t
                if best is None or score<best[0]:best=(score,t,inside,moves)
                if score[:2]==(0,0):break
            assert best is not None
            _,t,inside,moves=best
            h,z=self.target(t,w);g=self.live(d,w)
            key=g,h,moves
            if key not in self.links:
                self.add(-g,h,*(-e for e in moves));self.links.add(key)
            if z!=-1:
                core=self.obstruction(self.Dbase[t]&self.col[w],rules)
                if (z,core) not in self.learned:
                    self.learned.add((z,core));self.add(-z,*(-e for e in core))
            for j in bits(inside):
                assert k>1
                prove(t,j,k-1)
        prove(self.root,3,depth)
        return False
    def solve(self,deadline):
        while time.monotonic()<deadline:
            self.s.conf_budget(18000)
            sat=self.s.solve_limited()
            if sat is None:continue
            if not sat:return "UNSAT",None
            self.nmodels+=1
            M={z for z in self.s.get_model() if z>0}
            A=[sum(1<<j for j,e in enumerate(row) if e in M) for row in self.E]
            P=p6(A)
            if P:
                self.ncuts+=len(P)
                for p in P:
                    self.add(*(-self.E[a][b] if j==i+1 else self.E[a][b]
                               for i,a in enumerate(p) for j,b in enumerate(p) if i<j))
            else:
                self.npatch+=1
                if self.refine(A):return "SAT",A
        return "UNKNOWN",None
'''
exec(src)
S=sorted((s for s in product(range(2,7),range(3,7),range(3,7),range(5))
          if sum(s)<=10),key=lambda s:(sum(s),s))
assert len(S)==15
start=time.monotonic()
for s in S:
    if time.monotonic()-start>233:break
    p=Search(s)
    status,A=p.solve(min(start+242,time.monotonic()+14))
    print(s,status,"models",p.nmodels,"patches by loss rank",p.hist,"outside cores",len(p.learned),
          "move clauses",len(p.links),"survivor",A,flush=True)
    p.s.delete()
print("seconds",round(time.monotonic()-start,1))
```
