```python
from pathlib import Path
import tempfile, shutil, time
work = Path(tempfile.mkdtemp(prefix="octagon_tilt_"))
core = r'''
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter
from math import gcd
import sympy as sp

S = sp.Symbol("s")
N = 8
E = tuple(combinations(range(N), 2))
bd = tuple(e for e in E if e[1]-e[0] in (1,N-1))
diags = tuple(e for e in E if e not in bd)
extseed = ((0,2),(0,3),(3,6),(3,7),(4,6))
fac = ((0,5),(1,5),(2,5))
def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b
def mul(A,B):
    C={}
    for i,a in A.items():
        for j,b in B.items():
            C[i+j]=C.get(i+j,0)+a*b
    return C
class Chart:
    def __init__(self,T,edge,degree):
        self.T=tuple(T)
        self.rad=4*degree+9
        self.h=self.rad//2
        self.step=[self.rad**i for i in range(len(T))]
        self.off=self.h*sum(self.step)
        self.bits=16*degree+16
        self.mask=(1<<self.bits)-1
        self.base=1<<self.bits
        p={e:{0:(self.base if e==edge else 1)} for e in bd}
        p.update({e:{v:1} for e,v in zip(T,self.step)})
        def expand(e):
            if e not in p:
                f=next(f for f in T if cross(e,f))
                a,b,c,d=sorted((*e,*f))
                A=mul(expand((a,b)),expand((c,d)))
                B=mul(expand((a,d)),expand((b,c)))
                for i,v in B.items(): A[i]=A.get(i,0)+v
                u=self.step[T.index(f)]
                p[e]={i-u:v for i,v in A.items()}
            return p[e]
        for e in E: expand(e)
        self.p=p
    def unpack(self,v):
        out=[]
        while v:
            out.append(v & self.mask)
            v >>= self.bits
        return out
    def coords(self,k):
        return tuple((k+self.off)//u%self.rad-self.h for u in self.step)
    def rows(self,P,j):
        rows=defaultdict(dict)
        for k,v in P.items():
            q=(k+self.off)//self.step[j]%self.rad-self.h
            rows[k-q*self.step[j]][q]=v
        return rows
def diffpol(ch,C,L,R):
    a=ch.unpack(C*C); b=ch.unpack(L*R)
    return tuple((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
@lru_cache(maxsize=50000)
def negpositive(p):
    p=list(p)
    while p and not p[-1]: p.pop()
    while p and not p[0]: p.pop(0)
    if not p or min(p)>=0: return False
    if p[0]<0 or p[-1]<0: return True
    f=sp.Poly.from_list(p[::-1],S,domain=sp.ZZ)
    return any(m%2 and g.count_roots(0,sp.oo)>0 for g,m in f.sqf_list()[1])
def polynomial(ch,v):
    return sum(a*S**i for i,a in enumerate(ch.unpack(v)))
'''
(work/"tilt.py").write_text(core)
exec(core)
print("work", work, "compiler", shutil.which("g++") or shutil.which("clang++"), flush=True)
ch=Chart(extseed,(0,7),8)
P=mul(ch.p[fac[0]],ch.p[fac[2]])
for d in range(1,7):
    P=mul(P,ch.p[fac[1]])
    stats=Counter()
    for j in range(5):
        for k,row in ch.rows(P,j).items():
            low,high=min(row),max(row)
            stats["gaps"]+=high-low+1-len(row)
            for q in range(low+1,high):
                L,C,R=(row.get(i,0) for i in (q-1,q,q+1))
                if not L*R: continue
                stats["triples"]+=1
                h=diffpol(ch,C,L,R)
                if min(h)<0:
                    stats["mixed_or_negative"]+=1
                    if negpositive(h):
                        stats["hits"]+=1
                        if stats["hits"]==1:
                            print("HIT",d,j,ch.coords(k),q,h,flush=True)
    print("d",d,dict(stats),flush=True)
for e in bd:
    c=Chart(extseed,e,8)
    A=mul(c.p[fac[0]],c.p[fac[2]])
    for _ in range(6): A=mul(A,c.p[fac[1]])
    def f(q):
        return polynomial(c,A.get(sum(x*y for x,y in zip((-6,0,q,-8,-8),c.step)),0))
    lr=[f(i) for i in (-1,0,1)]
    assert [v.subs(S,1) for v in lr]==[171704,201616,171704]
    print("edge",e,"L,C,R",*[sp.factor(v) for v in lr],flush=True)
```
