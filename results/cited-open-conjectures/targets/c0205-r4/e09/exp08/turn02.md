```python
from pathlib import Path
w = Path("/home/runner/work/_temp/w/shore-cut-0m0md23w")
code = r'''
from itertools import combinations
from math import ceil
from threading import Timer
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, ITotalizer
from pysat.solvers import Solver
from shorecore import setup, bits, reach, checks, certify, seed

class Joint:
    def __init__(self,t,strict=True):
        self.t,self.strict=t,strict
        self.f,self.u,self.v,self.X,self.S,self.allowed=setup(t)
        f,u,v,X,S,A=self.f,self.u,self.v,self.X,self.S,self.allowed
        n=self.n=len(A)
        self.pool=IDPool()
        var=self.pool.id
        F=self.F=[]
        add=F.append
        self.a=a={(i,j):var(('arc',i,j)) for i,row in enumerate(A) for j in bits(row)}
        self.e=list(a)
        self.o=o=[var(('out',i)) for i in range(n)]
        self.d=d=[var(('in',i)) for i in range(n)]
        self.r=r=[var(('both',i)) for i in range(n)]
        self.h=h={}
        self.c=c={}
        self.bad=bad={}
        self.L=L={}
        self.R=R={}
        def card(xs,k,lower=False,guard=()):
            xs=list(xs)
            if lower and k<=0 or not lower and k>=len(xs): return
            if lower and k>len(xs) or not lower and k<0:
                add(list(guard));return
            cn=(CardEnc.atleast if lower else CardEnc.atmost)(xs,k,vpool=self.pool)
            F.extend(list(guard)+cl for cl in cn.clauses)
        for i in range(n):
            for flag,vs in [(o[i],[b for (p,q),b in a.items() if p==i]),
                            (d[i],[b for (p,q),b in a.items() if q==i])]:
                card(vs,3,True)
                card(vs,3,guard=[flag])
                card(vs,4,True,[-flag])
            add([o[i],d[i]])
            add([-r[i],o[i]]);add([-r[i],d[i]]);add([-o[i],-d[i],r[i]])
        add([a[u,v]]);add([o[u]]);add([d[v]])
        for i in range(9):
            for j in bits(seed[i]):
                add([b for (p,q),b in a.items() if (f[p],f[q])==(i,j)])
        for e,b in a.items():
            i,j=e
            z=h[e]=var(('heavy',e))
            for k in (b,o[i],d[j]): add([-z,k])
            add([z,-b,-o[i],-d[j]])
            g=c[e]=z if strict else var(('witness',e))
            if not strict:
                b0=bad[e]=var(('uncovered',e))
                add([-g,z]);add([-b0,z]);add([-g,-b0]);add([-z,g,b0])
            if e==(u,v): add([g])
            l=L[e]=[var(('X',e,k)) for k in range(n)]
            rr=R[e]=[var(('Y',e,k)) for k in range(n)]
            ss=[var(('S',e,k)) for k in range(n)]
            add([-g,l[i]]);add([-g,rr[j]])
            for k in range(n):
                add([-g,l[k],rr[k],ss[k]])
                add([-l[k],-rr[k]]);add([-l[k],-ss[k]]);add([-rr[k],-ss[k]])
                add([-l[k],g]);add([-rr[k],g]);add([-ss[k],g])
                if e==(u,v):
                    add([l[k] if X>>k&1 else ss[k] if S>>k&1 else rr[k]])
            card(ss,2)
            add([-g]+[l[k] for k in range(n) if k!=i])
            add([-g]+[rr[k] for k in range(n) if k!=j])
            for (p,q),ab in a.items():
                if (p,q)!=e: add([-ab,-l[p],-rr[q]])
        for eps in (0,1):
            for i in range(n):
                es=[e for e in a if e[eps]==i]
                for k in range(n):
                    card([(R if eps==0 else L)[e][k] for e in es],1)
        if strict:
            # Unary thresholds, using only the sound implication count>=j -> rhs[j-1].
            def upper(xs,top):
                with ITotalizer(lits=list(xs),ubound=top,top_id=self.pool.top) as tot:
                    self.pool.top=tot.top_id
                    F.extend(tot.cnf.clauses)
                    return list(tot.rhs)
            hh=upper(h.values(),n+n//3)
            profiles=[]
            for nr in range(n+1):
                for p in range(n-nr+1):
                    q=n-nr-p
                    if min(p,q)<4+nr: continue
                    nc=max(ceil((n+nr)/(n-6)),ceil((max(p,q)+nr)/((n-5)//2)))
                    hi=n+nr-nc
                    lo=max(p,q)+4*nr+max(0,3-nr)
                    if lo<=hi: profiles.append((nr,p,q,lo,hi))
            self.profiles=profiles
            sels=[]
            for nr,p,q,lo,hi in profiles:
                z=var(('prof',nr,p,q))
                sels.append(z)
                if hi<len(hh): add([-z,-hh[hi]])
            add(sels)
            for vals,arr in [(lambda P:P[0],r),(lambda P:n-P[1],o),(lambda P:n-P[2],d)]:
                poss=sorted({vals(P) for P in profiles})
                pos=upper(arr,max(poss));neg=upper([-x for x in arr],n-min(poss))
                for P,z in zip(profiles,sels):
                    v0=vals(P)
                    if v0<len(pos):add([-z,-pos[v0]])
                    if n-v0<len(neg):add([-z,-neg[n-v0]])
            # Two tails and two heads cannot induce a heavy 4-cycle.
            for i,j in combinations(range(n),2):
                for x,y in combinations(bits(A[i]&A[j]),2):
                    add([-h[i,x],-h[i,y],-h[j,x],-h[j,y]])
        # Lex leaders for permutations of interchangeable vertices; one common word.
        keys=list(range(n))*2+list(a)
        word=o+d+list(a.values())
        for i,j in combinations(range(n),2):
            if f[i]!=f[j] or i in (u,v) or j in (u,v): continue
            def swap(k):return j if k==i else i if k==j else k
            other=[o[swap(k)] for k in range(n)]+[d[swap(k)] for k in range(n)]+[
                a[swap(p),swap(q)] for p,q in a]
            pref=None
            for b,bb in zip(word,other):
                if b==bb:continue
                add(([] if pref is None else [-pref])+[-b,bb])
                nxt=var()
                # Equality at this position propagates the equal-prefix flag.
                for k,kk in [(b,bb),(-b,-bb)]:
                    add(([] if pref is None else [-pref])+[k,kk,nxt])
                pref=nxt
        # Short connectivity clauses from all quotient bipartitions and two deletions.
        full=(1<<n)-1
        cuts=set()
        for m in range(1,511):
            xx=sum(1<<i for i in range(n) if m>>f[i]&1)
            yy=full^xx
            cross=[(i,j,b) for (i,j),b in a.items() if xx>>i&1 and yy>>j&1]
            if len(cross)>8+2*max(n-1,1):continue
            for i,j in combinations(range(n),2):
                s=(1<<i)|(1<<j)
                if not xx&~s or not yy&~s: continue
                cl=tuple(b for p,q,b in cross if not (s>>p&1 or s>>q&1))
                if len(cl)<=8: cuts.add(cl)
        F.extend(map(list,sorted(cuts)))
        self.sol=None
        self.cuts=set()

    def bound(self,bs,k):
        self.F.extend(CardEnc.atmost(list(bs),k,vpool=self.pool).clauses)

    def start(self,name='g4'):
        self.sol=Solver(name=name,bootstrap_with=self.F)
        return self.sol

    def sep(self,A):
        n=self.n
        full=(1<<n)-1
        B=[sum(1<<i for i,row in enumerate(A) if row>>j&1) for j in range(n)]
        new=set()
        for k in range(3):
            for ds in combinations(range(n),k):
                s=sum(1<<i for i in ds);rem=full^s
                rt=(rem&-rem).bit_length()-1
                for flip,D in enumerate((A,B)):
                    x=reach(D,rt,s);y=rem^x
                    if not y:continue
                    if flip:x,y=y,x
                    cl=tuple(b for (p,q),b in self.a.items() if x>>p&1 and y>>q&1)
                    assert cl not in self.cuts
                    new.add(cl)
        self.cuts.update(new)
        for cl in sorted(new):self.sol.add_clause(cl)
        return len(new)

    def solve(self,secs,ass=()):
        deadline=monotonic()+secs
        while monotonic()<deadline:
            self.sol.clear_interrupt()
            tm=Timer(max(.001,deadline-monotonic()),self.sol.interrupt)
            tm.start()
            try:result=self.sol.solve_limited(assumptions=list(ass),expect_interrupt=True)
            finally:tm.cancel();tm.join()
            if result!=True:return result,None
            pos=set(self.sol.get_model())
            A=[sum(1<<j for j in bits(row) if self.a[i,j] in pos)
               for i,row in enumerate(self.allowed)]
            if not self.sep(A):
                good,total=checks(A)
                assert good==total
                return True,A
        return None,None
'''
(w/"joint.py").write_text(code)
import sys,time,json
sys.path.insert(0,str(w))
from joint import Joint
from shorecore import certify,checks
for t in (2,3):
    st=time.monotonic()
    J=Joint(t)
    print("STRICT",t,"vars",J.pool.top,"clauses",len(J.F),"profiles",J.profiles,
          "build sec",round(time.monotonic()-st,2),flush=True)
    s=J.start()
    ok,A=J.solve(98)
    print("STRICT result",t,ok,"added connectivity clauses",len(J.cuts),"stats",s.accum_stats(),flush=True)
    if A is not None:
        W,H,B=certify(t,A)
        assert not B
        print("COUNTEREXAMPLE",A,checks(A),list(W.items()),flush=True)
    s.delete()
```
