```python
from itertools import combinations, combinations_with_replacement, product
from functools import reduce
from operator import or_, and_
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc
import time

patches = [
((2,3,3,0),[3586,453,2098,4080,1292,652,10,1066,538,297,153,13]),
((2,3,3,1),[3586,453,2098,8176,5388,4748,4106,5162,4634,4393,4249,4109,4088]),
((2,3,4,0),[7682,453,6194,8176,1292,652,10,1066,538,297,153,13,13]),
((2,4,3,0),[7170,965,4146,8176,2572,1420,10,2090,2090,1050,553,409,13]),
((3,3,3,0),[7170,901,4210,8176,2636,1292,2588,10,2090,1114,553,345,13]),
((2,3,3,2),[3586,453,2098,16368,13580,12940,12298,13354,12826,12585,12441,12301,4088,4088]),
((2,3,4,1),[7682,453,4146,16368,11532,8844,8202,11306,8730,8489,8345,8345,8205,8184]),
((2,3,5,0),[15874,453,8242,16368,4364,3724,10,4138,3610,297,297,297,153,13]),
((2,4,3,1),[7170,965,4146,16368,11020,9356,8202,10282,9242,9242,9001,8345,8205,8184]),
((2,4,4,0),[15362,965,8242,16368,4620,3340,10,10,4138,3098,553,553,281,13]),
((2,5,3,0),[14338,1989,8242,16368,5900,2188,10,4138,3610,3354,2842,1833,153,13]),
((3,3,3,1),[7170,901,4210,16368,10828,9484,10780,8202,10282,9306,8745,8537,8205,8184]),
((3,3,4,0),[15362,901,8306,16368,4620,4620,3340,10,4170,3130,585,585,313,13]),
((3,4,3,0),[14338,1925,8306,16368,5132,2572,2572,10,10,4202,2074,1129,537,13]),
((4,3,3,0),[14338,1797,8434,16368,5260,2572,2572,5148,10,4202,2202,1129,665,13])]
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t
def masks(A):
    n=len(A)
    full=(1<<(1<<n))-1
    cols=[(full//((1<<(1<<j))+1))<<(1<<j) for j in range(n)]
    allow=full&~cols[3]&~1
    for j in range(n):
        if A[j].bit_count()==10:allow &= ~cols[j]
    for m in range(1<<n):
        if m.bit_count()>10:allow &= ~(1<<m)
    for T in combinations(range(n),5):
        S=sum(1<<p for p in T)
        N=[A[p]&S for p in T]
        ds=[a.bit_count() for a in N]
        if max(ds)>2:continue
        ends=[p for p,d in zip(T,ds) if d==1]
        if len(ends)==2 and ds.count(0)<=1:
            t=1<<ends[0]
            for _ in range(4):t |= reduce(or_,(A[j]&S for j in bits(t)),0)
            iso=S&~t
            if iso.bit_count()!=ds.count(0):continue
            bad=[iso | (1<<p) for p in ends]
        elif len(ends)==4 and ds.count(2)==1:
            mid=T[ds.index(2)]
            bad=[(1<<p)|(1<<q) for p in bits(A[mid]&S) for q in bits(S&~(A[mid]|1<<mid))]
        else:continue
        for b in bad:
            f=allow
            for j in T:f &= cols[j] if b>>j&1 else ~cols[j]
            allow &= ~f
    return allow,cols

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

class CNF:
    def __init__(self):
        self.s=Solver(name="g4")
        self.top=0
    def var(self):
        self.top+=1
        return self.top
    def cap(self,vs,k):
        if len(vs)<=k:return
        if k<0:self.s.add_clause([]);return
        enc=CardEnc.atmost(vs,bound=k,top_id=self.top)
        self.top=max(self.top,enc.nv)
        self.s.append_formula(enc.clauses)
    def model(self):
        self.s.conf_budget(30000)
        if self.s.solve_limited() is None:return "unknown"
        m=self.s.get_model()
        return None if m is None else {e for e in m if e>0}

def realize(A,rows,until):
    n=len(A); k=len(rows)
    H=A[:]+rows[:]
    for j,m in enumerate(rows):
        for w in bits(m):H[w] |= 1<<(n+j)
    Q=CNF()
    E={(i,j):Q.var() for i,j in combinations(range(n,n+k),2)}
    for j,m in enumerate(rows):
        Q.cap([e for pair,e in E.items() if n+j in pair],10-m.bit_count())
    try:
        while time.monotonic()<until:
            M=Q.model()
            if M=="unknown":continue
            if M is None:return False
            G=H[:]
            for (p,q),e in E.items():
                if e in M:G[p]|=1<<q;G[q]|=1<<p
            pp=p6(G)
            if not pp:return G
            for P in pp:
                cl=[]
                for i,p in enumerate(P):
                    for j,q in enumerate(P[:i]):
                        e=E.get(tuple(sorted((p,q))))
                        if e:cl.append(-e if i==j+1 else e)
                Q.s.add_clause(cl)
        return "unknown"
    finally:Q.s.delete()

def test(A,until):
    n=len(A); full=(1<<n)-1
    assert not p6(A,1)
    allow,col=masks(A)
    N=[a|1<<j for j,a in enumerate(A)]
    C=list(combinations_with_replacement(range(n),3)); idx={c:i for i,c in enumerate(C)}
    root=idx[0,1,2]
    succ=[sorted({idx[tuple(sorted(d))] for d in product(*(bits(N[p]) for p in c))}) for c in C]
    safe=[full&~(N[a]|N[b]|N[c]) for a,b,c in C]
    available=[allow&~(col[a]|col[b]|col[c]) for a,b,c in C]
    def fp(chosen):
        ex=[sum(1<<w for w in range(n) if avail&chosen&col[w]) for avail in available]
        hist=[safe]
        while True:
            W=hist[-1]
            rep=[e | reduce(or_,(N[w] for w in bits(m)),0) for e,m in zip(ex,W)]
            V=[s & reduce(and_,(rep[D] for D in ds),full) for s,ds in zip(safe,succ)]
            if V==W:return hist
            hist.append(V)
    hist=fp(allow)
    rank=next((k for k,W in enumerate(hist) if not(W[root]&8)),None)
    base=(allow.bit_count(),rank,len(hist)-1)
    # Even if the fixed point already loses, test shared realizability of
    # precisely the two rounds passed with branch-specific outside rows.
    def shared(two):
        Q=CNF()
        sel={m:Q.var() for m in bits(allow)}
        for w in range(n):Q.cap([e for m,e in sel.items() if m>>w&1],10-A[w].bit_count())
        ent={}
        def state(D,w):
            if (D,w) not in ent:ent[D,w]=Q.var()
            return ent[D,w]
        pool=hist[1] if two else hist[-1]
        Rs={}
        def target(T,w):
            k=(T,w)
            if k in Rs:return Rs[k]
            h=Rs[k]=Q.var()
            opts=[sel[m] for m in bits(available[T]&col[w])]
            if two:
                if safe[T]&N[w]:return h
            else:
                opts += [state(T,j) for j in bits(pool[T]&N[w])]
            Q.s.add_clause([-h,*opts])
            return h
        if two:
            for D in succ[root]:
                Q.s.add_clause([state(D,w) for w in bits(pool[D]&N[3])])
            states=list(ent.keys())
        else:
            Q.s.add_clause([state(root,3)])
            states=[(D,w) for D,m in enumerate(pool) for w in bits(m)]
        for D,w in states:
            g=state(D,w)
            for T in succ[D]:
                if two and safe[T]&N[w]:continue
                Q.s.add_clause([-g,target(T,w)])
        checks=0
        try:
            while time.monotonic()<until:
                M=Q.model()
                if M=="unknown":continue
                if M is None:return ("UNSAT",checks)
                rows=[m for m,e in sel.items() if e in M]
                checks+=1
                ans=realize(A,rows,until)
                if ans=="unknown":break
                if ans is not False:
                    h=fp(sum(1<<m for m in rows))
                    assert h[min(2,len(h)-1) if two else -1][root]&8
                    return ("SAT",checks,rows,ans,sum(t.bit_count() for t in h[-1]))
                Q.s.add_clause([-sel[m] for m in rows])
            return ("UNKNOWN",checks)
        finally:Q.s.delete()
    result=shared(two=rank is not None)
    return base,("two-round" if rank is not None else "fixed-point"),result

start=time.monotonic()
for sig,A in patches:
    if time.monotonic()-start>235:break
    print(sig,test(A,min(start+245,time.monotonic()+12)),flush=True)
print("seconds",round(time.monotonic()-start,1))
```
