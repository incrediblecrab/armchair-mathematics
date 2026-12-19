```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import reduce
from operator import or_
from collections import Counter
import time, base64, zlib

src=r'''
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import reduce
from operator import or_
from pysat.solvers import Solver
from pysat.card import CardEnc
import time

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

def path6(A,limit=96):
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
    def __init__(self,sig):
        self.s=Solver(name="g4")
        self.s.add_clause([1])
        self.top=1
        self.sig=sig
        self.n=n=4+sum(sig)
        B,J,Y,U=self.groups=[list(range(4+sum(sig[:k]),4+sum(sig[:k+1]))) for k in range(4)]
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
            vs=[e for e in row if e>1]
            cap=10-row.count(1)
            if cap<0:self.add()
            elif len(vs)>cap:
                cn=CardEnc.atmost(vs,bound=cap,top_id=self.top)
                self.top=max(cn.nv,self.top)
                for c in cn.clauses:self.s.add_clause(c)
        for group in (B[1:],J,Y[1:],U):
            for p,q in combinations(group,2):
                pre=1
                for z in range(n):
                    if z in (p,q) or E[p][z]==E[q][z]:continue
                    a,h=E[p][z],E[q][z]
                    self.add(-pre,-a,h)
                    t=self.var()
                    self.add(-pre,a,h,t)
                    self.add(-pre,-a,-h,t)
                    pre=t
        cyc=(0,1,2,B[0],3,Y[0])
        for z in set(range(n))-set(cyc):
            for k in range(6):
                for ones in ({k},{k,(k+1)%6}):
                    self.add(*(-E[z][p] if h in ones else E[z][p] for h,p in enumerate(cyc)))
        self.initial={}
        for d in product(*(tuple(q for q in range(n) if self.mv(p,q)!=-1) for p in range(3))):
            D=tuple(sorted(d))
            if D not in self.initial:
                W={}
                for w in range(3,n):
                    near=[self.mv(p,w) for p in D]
                    if 1 in near:continue
                    g=self.var()
                    for e in near:self.add(-g,-e)
                    W[w]=g
                self.initial[D]=W
            self.add(*(-self.mv(p,q) for p,q in enumerate(d)),*self.initial[D].values())
        self.T=list(combinations_with_replacement(range(n),3))
        self.perm={T:sorted(set(permutations(T))) for T in self.T}
        allm=(1<<(1<<n))-1
        self.cols=[(allm//((1<<(1<<j))+1))<<(1<<j) for j in range(n)]
        self.domain=allm & ~self.cols[3] & ~1
        for mask in range(1<<n):
            if mask.bit_count()>10:self.domain &= ~(1<<mask)
        self.rules5=[]
        for T in combinations(range(n),5):
            S=sum(1<<j for j in T)
            pats={}
            for count in (1,2):
                for z in combinations(T,count):
                    t=sum(1<<j for j in z)
                    mask=self.domain
                    for j in T:mask &= self.cols[j] if t>>j&1 else ~self.cols[j]
                    pats[t]=mask
            self.rules5.append((T,S,pats))
        self.terminal={}
        self.links=set()
        self.cores=set()
        self.andcache={}
        self.patches=self.pcuts=self.nmodels=0
    def mv(self,p,q):return 1 if p==q else self.E[p][q]
    def conj(self,c):
        if -1 in c:return -1
        c=tuple(sorted(set(c)-{1}))
        if not c:return 1
        if len(c)==1:return c[0]
        if c not in self.andcache:
            g=self.andcache[c]=self.var()
            for l in c:self.add(-g,l)
        return self.andcache[c]
    def rows(self,A):
        E=self.E
        rules=[]
        for j,a in enumerate(A):
            if a.bit_count()==10:
                rules.append((tuple(sorted(E[j][u] for u in bits(a) if E[j][u]>1)),self.cols[j]))
        for T,S,pats in self.rules5:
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
            c=tuple(sorted(E[a][b] if A[a]>>b&1 else -E[a][b]
                           for a,b in combinations(T,2) if E[a][b]>1))
            mask=reduce(or_,(pats[t] for t in ts),0)
            if mask:rules.append((c,mask))
        rules.sort(key=lambda t:len(t[0]))
        allowed=self.domain
        for _,f in rules:allowed &= ~f
        return allowed,rules
    def obstruction(self,domain,rules):
        used=[]
        left=domain
        for c,mask in rules:
            if left&mask:
                used.append((c,mask))
                left &= ~mask
                if not left:break
        assert not left
        # Reverse-delete redundant premises using prefix and suffix covers.
        pref=[domain]
        for c,mask in used:pref.append(pref[-1]&~mask)
        suffix=domain
        keep=set()
        for i in reversed(range(len(used))):
            c,mask=used[i]
            if pref[i]&suffix:
                keep.update(c)
                suffix &= ~mask
        return tuple(sorted(keep))
    def refine(self,A,model):
        n=self.n
        N=[a|1<<j for j,a in enumerate(A)]
        full=(1<<n)-1
        cols=self.cols
        rows,rules=self.rows(A)
        bad=[[] for _ in range(n)]
        for T in self.T:
            dom=reduce(or_,(N[p] for p in T))
            usable=rows&~reduce(or_,(cols[p] for p in T))
            for w in range(3,n):
                if not (N[w]&~dom or cols[w]&usable):bad[w].append(T)
        adds=0
        for D,W in self.initial.items():
            if not any(all(N[p]>>q&1 for p,q in enumerate(d)) for d in self.perm[D]):continue
            for w,g in W.items():
                if g not in model:continue
                for T in bad[w]:
                    match=next((d for d in self.perm[T] if all(N[p]>>q&1 for p,q in zip(D,d))),None)
                    if match is None:continue
                    key=(T,w)
                    if key not in self.terminal:
                        h=self.var()
                        z=self.var()
                        inside=[self.conj([self.mv(w,j)]+[-self.mv(p,j) for p in T]) for j in range(n)]
                        self.add(-h,z,*inside)
                        self.terminal[key]=h,z
                    h,z=self.terminal[key]
                    if (D,w,match) not in self.links:
                        self.add(-g,*(-self.mv(p,q) for p,q in zip(D,match)),h)
                        self.links.add((D,w,match))
                    domain=self.domain&cols[w]&~reduce(or_,(cols[p] for p in T))
                    c=self.obstruction(domain,rules)
                    if (z,c) not in self.cores:
                        self.add(-z,*(-l for l in c))
                        self.cores.add((z,c))
                    adds+=1
                    break
                if adds>=64:return adds
        return adds
    def solve(self,deadline):
        while time.monotonic()<deadline:
            self.s.conf_budget(18000)
            sat=self.s.solve_limited()
            if sat is None:continue
            if not sat:return 'UNSAT',None
            model={z for z in self.s.get_model() if z>0}
            self.nmodels+=1
            A=[sum(1<<j for j,e in enumerate(row) if e in model) for row in self.E]
            P=path6(A)
            if P:
                self.pcuts+=len(P)
                for p in P:
                    self.add(*(-self.E[a][b] if j==i+1 else self.E[a][b]
                               for i,a in enumerate(p) for j,b in enumerate(p) if i<j))
                continue
            self.patches+=1
            if not self.refine(A,model):return 'SAT',A
        return 'UNKNOWN',None
'''
exec(src)
S=sorted((s for s in product(range(2,7),range(2,7),range(2,7),range(5))
          if sum(s)<=10 and (s[2]>=3 or s[0]>=4)),key=lambda s:(sum(s),s))
assert len(S)==44
start=time.monotonic()
stats=Counter()
records=[]
for s in S:
    if time.monotonic()-start>224:break
    p=Search(s)
    status,A=p.solve(min(start+234,time.monotonic()+4.6))
    rec=(s,status,p.nmodels,p.patches,len(p.cores),A)
    records.append(rec)
    stats[sum(s),status]+=1
    print(rec,flush=True)
    p.s.delete()
print("Summary",sorted(stats.items()),"seconds",round(time.monotonic()-start,1))
print("REPLAY",base64.b85encode(zlib.compress(src.encode(),9)).decode())
```
