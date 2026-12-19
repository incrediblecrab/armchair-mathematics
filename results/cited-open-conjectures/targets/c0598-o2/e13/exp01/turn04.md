```python
from itertools import combinations, product, combinations_with_replacement
from functools import reduce
from operator import or_
from collections import Counter
import time, zlib, base64

# Keep the replay source in stdout: the runner does not preserve files.
src=r'''
from itertools import combinations,product
from pysat.solvers import Solver
from pysat.card import CardEnc
from functools import reduce
from operator import or_

def bits(m):
    while m:
        k=m&-m
        yield k.bit_length()-1
        m-=k

def signatures():
    return sorted((s for s in product(range(2,9),range(1,8),range(1,8),range(7))
                   if sum(s)<=10),key=lambda s:(sum(s),s))

def paths(A,k=6,limit=96):
    R=[]
    def visit(p,S):
        for j in bits(A[p[-1]]&S):
            if len(p)+1==k:
                if p[0]<j:
                    R.append((*p,j))
                    if len(R)>=limit:return True
            elif visit((*p,j),S&~(A[p[-1]]|1<<j)):return True
    for j in range(len(A)):
        if visit((j,),((1<<len(A))-1)^(1<<j)):break
    return R

class Patch:
    def var(self):
        self.top+=1
        return self.top
    def add(self,*c):
        if 1 in c:return
        z=set(c)-{-1}
        if not any(-a in z for a in z):self.s.add_clause(sorted(z))
    def __init__(self,s):
        self.s=Solver(name="g4")
        self.s.add_clause([1])
        self.top=1
        n=self.n=4+sum(s)
        E=self.E=[[0]*n for _ in range(n)]
        B,J,Y,U=self.groups=[list(range(4+sum(s[:j]),4+sum(s[:j+1]))) for j in range(4)]
        def fix(p,q,val):E[p][q]=E[q][p]=1 if val else -1
        for p in range(n):fix(p,p,False)
        for p,q in combinations(range(4),2):fix(p,q,(p,q) in [(0,1),(1,2)])
        for p in range(4,n):
            fix(3,p,True)
            fix(0,p,p in Y)
            if p not in Y:fix(1,p,p in J)
            if p in B+U:fix(2,p,p in B)
        for p,q in product(B,U):fix(p,q,True)
        for p in [1,2,B[0]]:fix(p,Y[0],False)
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
        for g in (B[1:],J,Y[1:],U):
            for p,q in combinations(g,2):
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
    def mv(self,p,q):return 1 if p==q else self.E[p][q]
    def pathcut(self,p):
        self.add(*(-self.E[a][b] if j==i+1 else self.E[a][b]
                   for i,a in enumerate(p) for j,b in enumerate(p) if i<j))
    def model(self):
        while self.s.solve():
            M={z for z in self.s.get_model() if z>0}
            A=[sum(1<<j for j,e in enumerate(row) if e in M) for row in self.E]
            P=paths(A)
            if not P:return A
            for p in P:self.pathcut(p)
        return None

def rowdata(A):
    n=len(A)
    full=(1<<(1<<n))-1
    cols=[(full//((1<<(1<<j))+1))<<(1<<j) for j in range(n)]
    base=full&~cols[3]&~1
    for j in range(n):
        if A[j].bit_count()>=10:base &= ~cols[j]
    if n>10:
        for k in range(11,n+1):
            for S in combinations(range(n),k):base &= ~(1<<sum(1<<j for j in S))
    rows=base
    rules=[]
    for T in combinations(range(n),5):
        S=sum(1<<j for j in T)
        N=[A[j]&S for j in T]
        ds=[z.bit_count() for z in N]
        if max(ds)>2:continue
        ends=[j for j,d in zip(T,ds) if d==1]
        if len(ends)==2 and ds.count(0)<=1:
            reached=1<<ends[0]
            for _ in range(4):reached |= reduce(or_,(A[j]&S for j in bits(reached)),0)
            iso=S&~reached
            if iso.bit_count()!=ds.count(0):continue
            ts=[iso | (1<<j) for j in ends]
        elif len(ends)==4 and ds.count(2)==1:
            mid=T[ds.index(2)]
            ts=[(1<<a)|(1<<b) for a in bits(A[mid]&S) for b in bits(S&~(A[mid]|1<<mid))]
        else:continue
        for t in ts:
            mask=full
            for j in T:mask &= cols[j] if t>>j&1 else ~cols[j]
            rows &= ~mask
            rules.append((T,t,mask))
    return cols,rows,rules
'''
exec(src)
def diagnosis(A):
    n=len(A)
    cols,rows,_=rowdata(A)
    N=[a|1<<j for j,a in enumerate(A)]
    L=[tuple(bits(a)) for a in N]
    def dest(C):
        return sorted({tuple(sorted(d)) for d in product(*(L[p] for p in C))})
    from functools import lru_cache
    @lru_cache(None)
    def covers(T):
        a,b,c=T
        avail=rows&~(cols[a]|cols[b]|cols[c])
        dominated=N[a]|N[b]|N[c]
        return sum(1<<w for w in range(n)
                   if not (N[w]&~dominated or cols[w]&avail))
    best=0
    data=None
    for d in dest((0,1,2)):
        a,b,c=d
        replies=N[3]&~(N[a]|N[b]|N[c])
        assert replies
        lost=both=0
        T1=dest(d)
        why={}
        for t in T1:
            z=covers(t)&replies
            lost |= z
            if 3 in t:both |= z
            for w in bits(z):why.setdefault(w,t)
        rank=2 if both==replies else 1 if lost==replies else 0
        if rank>best:
            best=rank;data=d,dict((w,why[w]) for w in bits(replies))
        if rank==2:break
    return best,data,rows.bit_count()
start=time.monotonic()
stats=Counter()
examples={}
for sig in signatures():
    p=Patch(sig)
    A=p.model()
    p.s.delete()
    if A is None:continue
    k,why,nr=diagnosis(A)
    stats[sum(sig),k]+=1
    examples.setdefault(k,(sig,A,why,nr))
print("Sample per feasible signature: (deg(r), 0=survives two rounds, 1=two-round loss, 2=loss even requiring r on second cop move):",sorted(stats.items()))
print("Examples:",examples,"seconds",round(time.monotonic()-start,1))
print("MODULE",base64.b85encode(zlib.compress(src.encode(),9)).decode())
```
