```python
from pathlib import Path
src = r'''
import numpy as np
from random import Random
from fractions import Fraction
from math import prod
from functools import reduce, lru_cache
from operator import xor
from collections import defaultdict, Counter

def reducevec(x, p):
    z = 0
    while x and (k := x.bit_length()) in p:
        a,b = p[k]
        x ^= a
        z ^= b
    return x,z

def rank(xs):
    p = {}
    for x in xs:
        x,_ = reducevec(int(x),p)
        if x: p[x.bit_length()] = (x,0)
    return len(p)

def uorder(m):
    return 2**(m*(m-1)//2)*prod(2**i-(-1)**i for i in range(1,m+1))

def gorder(m):
    return 2**(m*(m-1))*(2**m-(-1)**m)*prod(4**i-1 for i in range(1,m))

class Space:
    def __init__(s,m):
        s.m=m; s.d=2*m; s.n=4**m
        s.V=np.arange(s.n,dtype=np.uint16)
        s.E=[1<<i for i in range(s.d)]
        lo=(s.n-1)//3
        v=s.V; a=v&lo; b=(v>>1)&lo
        s.J=b|((a^b)<<1); s.F=v^b
        s.swap=(a<<1)|b
        s.pc=np.array([i.bit_count()%2 for i in range(s.n)],np.uint8)
        s.q=s.pc[a|b]
        s.rng=Random(4711+m)
    def perm(s,cols):
        p=s.V.copy()
        for e,c in zip(s.E,cols): p[e:2*e]=p[:e]^c
        return p
    def parity(s,p):
        return rank(e^int(p[e]) for e in s.E)%2
    def randomU(s):
        # Uniform orthonormal frame over F4: at each step take a uniform
        # unit vector in the Hermitian perpendicular of the preceding ones.
        v=s.V; cols=[]
        while len(cols)<s.d:
            ns=v[s.q[v]!=0]
            x=int(ns[s.rng.randrange(len(ns))]); y=int(s.J[x])
            cols.extend((x,y))
            v=v[(s.pc[s.swap[x]&v]|s.pc[s.swap[y]&v])==0]
        return s.perm(cols)

@lru_cache(None)
def sp(m): return Space(m)

class Elem:
    def __init__(self,m,h,field):
        self.s=s=sp(m); self.h=h; self.field=field
        # Vector colours are only a necessary filter. Every accepted map
        # is reconstructed from all its columns and tested as an isometry.
        v=s.V; x=v; c=s.q.astype(np.uint32)
        for k in range(min(s.d+1,10)):
            x=h[x]
            c=3*c+(x==v).astype(np.uint32)+(s.pc[s.swap[v]&x]<<1)
            if field:
                c=5*c+(x==s.J[v])+(2*(x==(s.J^v)))+(s.pc[s.swap[s.J[v]]&x]<<2)
        self.colors=c
        vals,cnts=np.unique(c,return_counts=True)
        self.sig=(vals.tobytes(),cnts.tobytes())
        self.plan=None
        self.cache={}
    def setup(self):
        if self.plan is not None: return
        s=self.s; h=self.h; d=s.d; ff=self.field
        prev=[]; piv={}; self.plan=[]
        rng=Random(382)
        starts=s.E+[rng.randrange(1,s.n) for _ in range(30)]
        while len(prev)<d:
            best=None
            for v in starts:
                if not reducevec(v,piv)[0]: continue
                ps=piv.copy(); new=[]; x=v
                while True:
                    a,mask=reducevec(x,ps)
                    if not a: break
                    for y in ((x,int(s.J[x])) if ff else (x,)):
                        a,mask=reducevec(y,ps)
                        assert a
                        idx=len(prev)+len(new)
                        ps[a.bit_length()]=(a,mask^(1<<idx))
                        new.append(y)
                    x=int(h[x])
                cs=prev+new
                gr=rank(sum(int(s.pc[s.swap[z]&y])<<i for i,y in enumerate(cs)) for z in cs)
                key=(len(new),gr)
                if best is None or key>best[0]: best=key,v,new,ps,mask
                if len(cs)==d: break
            _,v,new,ps,mask=best
            self.plan.append((v,tuple(new),len(prev),mask))
            prev+=new; piv=ps
        self.basis=prev
        self.coords=[reducevec(e,piv)[1] for e in s.E]
    def prepare(self, target):
        self.setup()
        s=self.s
        levels=[]
        for v,new,b,mask in self.plan:
            w=s.V[target.colors==self.colors[v]]
            xs=[]; x=w
            for i,y in enumerate(new):
                if self.field and i%2: z=s.J[x]; x=target.h[x]
                else:
                    z=x
                    if not self.field: x=target.h[x]
                xs.append(z)
            keep=np.ones(len(w),dtype=bool)
            for i,y in enumerate(new):
                keep &= s.q[xs[i]]==s.q[y]
                for j in range(i):
                    keep &= s.pc[s.swap[xs[i]]&xs[j]]==s.pc[s.swap[y]&new[j]]
            xs=[z[keep] for z in xs]
            rel=x[keep].copy()
            for j,z in enumerate(xs):
                if mask>>(b+j)&1: rel^=z
            cross=[(i,j,int(s.pc[s.swap[y]&self.basis[j]]))
                   for i,y in enumerate(new) for j in range(b)]
            levels.append((w[keep],xs,rel,[j for j in range(b) if mask>>j&1],cross))
        return levels

def choices(s,level,cols):
    w,xs,rel,pm,cross=level
    want=reduce(xor,(cols[j] for j in pm),0)
    ok=(rel==want)
    for i,j,bit in cross: ok &= s.pc[s.swap[cols[j]]&xs[i]]==bit
    return np.flatnonzero(ok)

def extend(a,b,lv,k,cols):
    if k==len(lv):
        s=a.s
        p=s.perm([reduce(xor,(z for i,z in enumerate(cols) if mask>>i&1),0)
                  for mask in a.coords])
        assert np.array_equal(s.q[p],s.q) and np.array_equal(p[a.h],b.h[p])
        if a.field: assert np.array_equal(p[s.J],s.J[p])
        return p
    for i in choices(a.s,lv[k],cols):
        p=extend(a,b,lv,k+1,cols+[int(z[i]) for z in lv[k][1]])
        if p is not None: return p
    return None

def transporter(a,b):
    if a.sig!=b.sig: return None
    return extend(a,b,a.prepare(b),0,[])

def central(a):
    s=a.s; lv=a.prepare(a); n=1; odd=False
    for k,(v,new,b,mask) in enumerate(a.plan):
        fixed=a.basis[:b]; w,xs,*_=lv[k]
        todo={int(w[i]):i for i in choices(s,lv[k],fixed)}
        orbit={v}; gens=[]
        for u,i in todo.items():
            if u in orbit: continue
            p=extend(a,a,lv,k+1,fixed+[int(z[i]) for z in xs])
            if p is None: continue
            odd |= bool(s.parity(p)); gens.append(p)
            front=np.array(list(orbit),np.uint16)
            while len(front):
                nxt=set(map(int,np.concatenate([g[front] for g in gens])))-orbit
                orbit.update(nxt); front=np.array(list(nxt),np.uint16)
        assert orbit<=todo.keys()
        n*=len(orbit)
    return n,odd

def direct(a,b,n):
    s=sp(n); l=len(a)
    return a[s.V%l]+l*b[s.V//l].astype(np.uint16)

def catalog(m,anti,lower):
    s=sp(m); groups=defaultdict(list); elems=[]; left=uorder(m)
    def add(h):
        nonlocal left
        a=Elem(m,h,True)
        for b in groups[a.sig]:
            if transporter(a,b) is not None: return
        c,odd=central(a)
        assert not odd and uorder(m)%c==0
        left-=uorder(m)//c
        assert left>=0
        groups[a.sig].append(a); elems.append(h)
    add(s.F if anti else s.V)
    for i in range(1,m//2+1):
        for a in lower[i]:
            for b in lower[m-i]:
                add(direct(a,b,m))
    trials=0
    while left and trials<12000:
        h=s.randomU()
        add(h[s.F] if anti else h)
        trials+=1
    print("U-catalog",m,anti,"classes",len(elems),"unaccounted",left,"draws",trials,flush=True)
    assert left==0
    return elems

def fuse(m,cat):
    s=sp(m); buckets=defaultdict(list); rows=[]
    for h in cat:
        a=Elem(m,h,False)
        for b,odd in buckets[a.sig]:
            p=transporter(a,b)
            if p is not None and (odd or not s.parity(p)): break
        else:
            c,odd=central(a)
            if odd: c//=2
            buckets[a.sig].append((a,odd))
            t=h; o=1
            while not np.array_equal(t,s.V): t=h[t]; o+=1
            rows.append((o,tuple(int(h[e]) for e in s.E),c))
    S=sum(Fraction(1,c) for _,_,c in rows)
    print("FUSION",m,"classes",len(rows),"S",S,"delta",1-S,
          "gap",(236-325*S)*gorder(m),flush=True)
    print("parent (order,centralizer):multiplicity",sorted(Counter((o,c) for o,_,c in rows).items()),flush=True)
    return rows
'''
Path("q24field.py").write_text(src)
exec(src)
L={}; A={}
for m in range(1,5):
    L[m]=catalog(m,False,L)
    A[m]=catalog(m,True,A)
    np.savez("q24cat%d.npz"%m,L=L[m],A=A[m])
    if m>=3:
        rows=fuse(m,L[m]+(A[m] if m%2==0 else []))
        print("representatives",m,rows,flush=True)
```


