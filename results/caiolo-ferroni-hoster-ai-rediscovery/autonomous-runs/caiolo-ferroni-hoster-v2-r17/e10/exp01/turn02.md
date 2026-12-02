```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="dualchow_q4_"))
print("workspace:", work, flush=True)
src = r'''
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import gcd, prod
from fractions import Fraction
import numpy as np

def points(d,q):
    return [v for v in product(range(q),repeat=d) if next((a for a in v if a),0)==1]

def norm(v,q):
    a=next((x for x in v if x),0)
    return tuple(x*pow(a,-1,q)%q for x in v) if a else tuple(v)

def mask(indices):
    return sum(1<<int(i) for i in indices)

class Geo:
    def __init__(self,d,q):
        self.d,self.P=d,points(d,q)
        n=len(self.P)
        self.all=(1<<n)-1
        self.index={v:i for i,v in enumerate(self.P)}
        self.sub=[]
        for e in range(d):
            for piv in combinations(range(d),e):
                slots=[(i,j) for i,a in enumerate(piv) for j in range(a+1,d) if j not in piv]
                for vals in product(range(q),repeat=len(slots)):
                    rows=[[int(j==a) for j in range(d)] for a in piv]
                    for (i,j),v in zip(slots,vals):
                        rows[i][j]=v
                    inds=[self.index[norm(tuple(sum(w[i]*rows[i][j] for i in range(e))%q
                                                for j in range(d)),q)] for w in points(e,q)]
                    loc={0:0}
                    for b,i in enumerate(inds):
                        loc.update({x|(1<<i):y|(1<<b) for x,y in loc.items()})
                    self.sub.append((e,mask(inds),loc))
        self.hyps=[y for e,y,_ in self.sub if e==d-1]
        if d>=4:
            return
        if not d:
            self.code=[0]; self.ids=[0]; self.states=[(0,0)]
            return
        P=np.array(self.P,dtype=np.int32)
        nz=[v for v in product(range(q),repeat=d) if any(v)]
        mats=np.array(list(product(self.P,*([nz]*(d-1)))),dtype=np.int32)
        vals=P@mats % q
        lookup=np.array([self.index.get(norm(v,q),-1)
                         for v in product(range(q),repeat=d)],dtype=np.int32)
        perm=lookup[vals@np.array([q**j for j in reversed(range(d))])]
        perm=perm[(perm>=0).all(axis=1)]
        def lut(lo,hi):
            arr=np.zeros((1<<(hi-lo),len(perm)),dtype=np.int32)
            for m in range(1,len(arr)):
                b=m&-m
                arr[m]=arr[m-b] | (1<<perm[:,lo+b.bit_length()-1])
            return arr
        cut=(n+1)//2
        l,h=lut(0,cut),lut(cut,n)
        def images(m):
            return l[m&((1<<cut)-1)] | h[m>>cut]
        code=np.zeros(1<<n,dtype=np.int32)
        for m in range(1,1<<n):
            b=m&-m
            code[m]=code[m-b]+3**(b.bit_length()-1)
        ids=np.full(3**n,-1,dtype=np.int32)
        states=[]
        span=[all(m&~y for y in self.hyps) for m in range(1<<n)]
        used=np.zeros(1<<n,dtype=bool)
        for f in range(1<<n):
            if used[f]: continue
            fi=images(f); used[fi]=True
            cf=code[fi]; comp=self.all^f; t=comp
            while True:
                if span[f|t] and ids[code[f]+2*code[t]]<0:
                    ids[cf+2*code[images(t)]]=len(states)
                    states.append((f,t))
                if not t: break
                t=(t-1)&comp
        self.code,self.ids,self.states=code,ids,states

def lin(terms,n):
    a=[0]*n
    for v,m in terms:
        if m==1:
            for i,b in enumerate(v): a[i]+=b
        else:
            for i,b in enumerate(v): a[i]+=b*m
    return tuple(a)

class Record:
    def __init__(self,E,d,f,sub,kernels,selfs):
        self.E,self.d=E,d
        n=E.K+1
        self.partcache={}
        self.wholecache={}
        self.kernels=list(kernels)
        for h,m in selfs:
            self.kernels.append((self,h,m))
        src=lin([(v.whole(d),m) for v,m in sub]+
                [(v.part(d,h),m) for v,h,m in kernels],2*n)
        A,H=list(src[:n]),list(src[n:])
        if not d:
            A[0]=H[0]=1
        for k in range(1,n):
            if not f:
                A[k]=H[k]=0
                continue
            for h,m in selfs:
                for j,wa,wh in E.weights(d,d,h)[k]:
                    b=A[j]*m
                    A[k]+=b*wa; H[k]+=b*wh
        self.A,self.H=tuple(A),tuple(H)
    def part(self,d,h):
        key=(d,h)
        if key not in self.partcache:
            w=self.E.weights(d,self.d,h)
            a=self.A
            self.partcache[key]=tuple(sum(a[j]*z[l] for z in row for j in [z[0]])
                                      for l in (1,2) for row in w)
        return self.partcache[key]
    def whole(self,d):
        if d not in self.wholecache:
            self.wholecache[d]=lin([(v.part(d,h),m) for v,h,m in self.kernels],
                                   2*(self.E.K+1))
        return self.wholecache[d]

class Engine:
    def __init__(self,q=3,K=12):
        self.q,self.K=q,K
        self.geo=[Geo(d,q) for d in range(5)]
        self.bound=prod((q**i-1)//(q-1) for i in range(1,K+5))
        self.bits=self.bound.bit_length()+1
        self.B=1<<self.bits
        self.D=[1,1]
        for c in range(2,K+5):
            self.D.append(self.D[-1]-self.B*self.D[-2])
        self.rec=[]
        for d,g in enumerate(self.geo[:4]):
            arr=[None]*len(g.states)
            self.rec.append(arr)
            for i,(f,t) in sorted(enumerate(g.states),key=lambda p:p[1][1].bit_count()):
                sub=Counter()
                kid=Counter()
                selfs=Counter({0:1})
                for e,y,loc in g.sub:
                    v=self.lower(e,loc[f&y],loc[t&y])
                    if v is not None: sub[v]+=1
                    if t&y==t: selfs[d-e]+=1
                    else:
                        v=self.lower(d,f,t&y)
                        if v is not None: kid[v,d-e]+=1
                arr[i]=Record(self,d,f,sub.items(),[(v,h,m) for (v,h),m in kid.items()],selfs.items())
    @lru_cache(None)
    def gauss(self,n,j):
        if not 0<=j<=n: return 0
        if not j: return 1
        return self.gauss(n-1,j-1)+self.q**j*self.gauss(n-1,j)
    @lru_cache(None)
    def weights(self,d,e,h):
        ret=[]; q=self.q
        for k in range(self.K+1):
            row=[]
            for j in range(k+1):
                c=d-e+k-j
                if c<=0 or h>k-j: continue
                m=(-1 if c%2==0 else 1)*self.gauss(k,j)*prod(q**(k-j)-q**a for a in range(h))
                row.append((j,m*self.D[c],m*self.D[c-1]))
            ret.append(row)
        return ret
    def lower(self,e,f,t):
        g=self.geo[e]
        i=g.ids[g.code[f]+2*g.code[t]]
        return self.rec[e][i] if i>=0 else None
    def gamma(self,v,r):
        b=self.bits
        a=tuple((v>>(i*b))&(self.B-1) for i in range((r-1)//2+1))
        assert v==sum(x<<(i*b) for i,x in enumerate(a)) and all(0<x<=self.bound for x in a)
        return a

class FixedFull:
    def __init__(self,E,f):
        g=E.geo[4]
        self.E,self.f=E,f
        self.missing=[y for y in g.hyps if not f&~y]
        self.cache={}
        self.sub=[]
        for e,y,loc in g.sub:
            ge=E.geo[e]
            self.sub.append((e,y,loc,ge.code[loc[f&y]],ge,E.rec[e]))
    def get(self,t):
        if t in self.cache: return self.cache[t]
        if any(not t&~y for y in self.missing):
            self.cache[t]=None
            return None
        sub=Counter(); kid=Counter(); selfs=Counter({0:1})
        for e,y,loc,cf,ge,arr in self.sub:
            s=t&y
            i=ge.ids[cf+2*ge.code[loc[s]]]
            if i>=0: sub[arr[i]]+=1
            if s==t: selfs[4-e]+=1
            else:
                v=self.get(s)
                if v is not None: kid[v,4-e]+=1
        v=Record(self.E,4,self.f,sub.items(),[(v,h,m) for (v,h),m in kid.items()],selfs.items())
        self.cache[t]=v
        return v

def primitive(a):
    while a and not a[-1]: a.pop()
    if not a: return []
    g=gcd(*a)
    return [x//g for x in a]
def sturm(p):
    seq=[primitive(list(p))]
    b=primitive([i*p[i] for i in range(1,len(p))])
    while b:
        a=seq[-1][:]
        seq.append(b)
        while len(a)>=len(b):
            h=len(a)-len(b)
            c=a[-1]*(1 if b[-1]>0 else -1)
            a=primitive([abs(b[-1])*x-(c*b[i-h] if i>=h else 0) for i,x in enumerate(a)])
        b=[-x for x in a]
    return seq
def rootcount(p):
    seq=sturm(p); g=seq[-1]
    if len(g)>1:
        a=primitive(list(p)); out=[0]*(len(a)-len(g)+1)
        while len(a)>=len(g):
            i=len(a)-len(g)
            out[i],rem=divmod(a[-1],g[-1])
            assert not rem
            for j,x in enumerate(g): a[i+j]-=out[i]*x
            while a and not a[-1]: a.pop()
        assert not a
        seq=sturm(out)
    def var(s):
        s=[x>0 for x in s if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(seq[0])-1,var([b[-1]*(-1)**(len(b)-1) for b in seq])-var([b[0] for b in seq])

def test(E,C,T):
    seen=[set() for _ in range(E.K-1)]
    best=None
    for t in T:
        v=C.get(t)
        if v is None: continue
        for k in range(2,E.K+1):
            p=E.gamma(v.H[k],k+4)
            if p not in seen[k-2]:
                d,z=rootcount(p)
                if z!=d:
                    print("FAIL q,rank,F,T,gamma,squarefree degree,negative roots",E.q,k+4,C.f,t,p,d,z,flush=True)
                    raise ArithmeticError("candidate")
                seen[k-2].add(p)
            if k==2:
                a,b,c=p; row=(Fraction(4*a*c,b*b),t,p)
                if best is None or row>best: best=row
    return list(map(len,seen)),best
'''
(work/"qsearch.py").write_text(src)
exec(compile(src,"qsearch.py","exec"))
from time import monotonic
from random import Random
start=monotonic()
E=Engine()
print("spanning quotient orbits including all-thin, dimensions 0..3:",
      [len(g.states) for g in E.geo[:4]],"setup seconds",int(monotonic()-start),flush=True)
g=E.geo[4]
line=mask(i for i,v in enumerate(g.P) if v[2:]==(0,0))
basis=[1<<g.index[tuple(int(i==j) for i in range(4))] for j in range(4)]
rng=Random(7304)
for f,base in [(line,basis[2]|basis[3]),(basis[0]|basis[1]|basis[2],basis[3])]:
    c=FixedFull(E,f)
    ts={base,g.all^f}
    for size in (1,3,7,13,20,28):
        avail=[i for i in range(40) if not ((base|f)>>i)&1]
        for _ in range(5): ts.add(base|mask(rng.sample(avail,size)))
    counts,best=test(E,c,ts)
    print("q=3, F, retained thin seed, #T, distinct gamma by rank 6..16, maximum rank-6 (ratio,T,gamma):",
          f,base,len(ts),counts,best,"elapsed seconds",int(monotonic()-start),flush=True)
```
