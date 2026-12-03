```python
from pathlib import Path
work = Path("/tmp/level_chain_x97mr76g")
sat_src = r'''
from sieve import *
from pysat.solvers import Solver
from bisect import bisect_right

class Flag:
    def __init__(self,q,k):
        self.q,self.k = q,k
        self.u = u = ci(5,q)
        self.s = s = len(u)-4
        self.db = Solver(name='cadical195')
        self.db.add_clause([1])
        self.n = 1
        self.dom = {}
        self.parts = []
        self.prepared = set()
        self.lazy = 0
        self.h = [[self.const(0)]*(s+1)]
        self.ds = []
        for j in range(1,k+1):
            h,d = [],[]
            for i in range(s+1):
                hi = min(u[i],j*u[s-i])
                h.append(self.const(j if i==s else 1) if i in (0,s)
                         else self.var(0,hi))
                dh = min(u[i],u[s-i])
                d.append(self.const(1) if i==0 else self.const(int(j==1)) if i==s
                         else self.var(0,dh))
            for i in range(s+1):
                self.addsum(self.h[-1][i],d[s-i],h[i])
                if j>1:
                    self.le(d[i],self.ds[-1][i])
                if j==1:
                    self.le(h[i],h[s-i])
            self.h.append(h)
            self.ds.append(d)
            for x in (h,d):
                self.parts.append(x)
                self.base(x,5,q,())

    def close(self):
        self.db.delete()

    def const(self,c):
        return (0,0,c)

    def var(self,lo,hi):
        if lo==hi: return self.const(lo)
        key = self.n+1
        self.n += hi-lo
        self.dom[key] = (lo,hi)
        for l in range(key+1,self.n+1):
            self.db.add_clause([-l,l-1])
        return (key,1,0)

    def bounds(self,v):
        key,sg,c = v
        if not key: return c,c
        lo,hi = self.dom[key]
        return (lo+c,hi+c) if sg==1 else (c-hi,c-lo)

    def ge(self,v,t):
        key,sg,c = v
        if not key: return 1 if c>=t else -1
        if sg==-1: return -self.ge((key,1,0),c-t+1)
        lo,hi = self.dom[key]
        t -= c
        return 1 if t<=lo else -1 if t>hi else key+t-lo-1

    def clause(self,*lits):
        ls = set(lits)
        if 1 in ls or any(-l in ls for l in ls): return
        ls.discard(-1)
        self.db.add_clause(list(ls))

    def le(self,x,y):
        for t in range(self.bounds(x)[0],self.bounds(x)[1]+1):
            self.clause(-self.ge(x,t),self.ge(y,t))

    def addsum(self,x,y,z):
        for a in range(self.bounds(x)[0],self.bounds(x)[1]+1):
            for b in range(self.bounds(y)[0],self.bounds(y)[1]+1):
                self.clause(-self.ge(x,a),-self.ge(y,b),self.ge(z,a+b))
                self.clause(self.ge(x,a+1),self.ge(y,b+1),-self.ge(z,a+b+1))

    def reflect(self,x,u):
        return [(key,-sg,a-c) for a,(key,sg,c) in zip(u,x[::-1])]

    def base(self,x,v,q,guard):
        u = ci(v,q)
        ng = tuple(-g for g in guard)
        for y in x[len(u):]:
            self.clause(*ng,-self.ge(y,1))
            self.clause(*ng,self.ge(y,0))
        xx = list(x[:len(u)])+[self.const(0)]*max(0,len(u)-len(x))
        for i,(y,cap) in enumerate(zip(xx,u)):
            self.clause(*ng,self.ge(y,0))
            self.clause(*ng,-self.ge(y,cap+1))
        for z in (xx,self.reflect(xx,u)):
            for i,(y,w) in enumerate(zip(z,z[1:])):
                lo,hi = self.bounds(y)
                for n in range(max(lo,0),min(hi,u[i])+1):
                    self.clause(*ng,self.ge(y,n+1),-self.ge(w,bound(i,n)+1))

    def val(self,v):
        key,sg,c = v
        return sg*self.values[key]+c if key else c

    def repair(self,x,v,q,guard=()):
        u = ci(v,q)
        xx = list(x[:len(u)])+[self.const(0)]*max(0,len(u)-len(x))
        for z in (xx,self.reflect(xx,u)):
            zval = tuple(self.val(y) for y in z)
            if not any(zval):
                continue
            e = zval[1] if len(z)>1 else 0
            z2 = zval[2] if len(z)>2 else 0
            inherited = max(0,q-(v-e))
            nq = max(inherited,int(z2<comb(e+1,2)))
            if (v,q)==(e,nq) or fits(trim(zval),e,nq):
                continue
            g = list(guard)
            if len(z)>1:
                g += [self.ge(z[1],e),-self.ge(z[1],e+1)]
            if nq>inherited:
                g.append(-self.ge(z[2],comb(e+1,2)))
            g = tuple(sorted(set(g)-{1}))
            tag = (tuple(z),e,nq,g)
            if tag not in self.prepared:
                self.prepared.add(tag)
                self.base(z,e,nq,g)
                self.lazy += 1
            else:
                self.repair(z,e,nq,g)

    def solve(self,cap):
        if any(c<0 for c in cap): return None
        ass = [-self.ge(y,c+1) for y,c in zip(self.h[-1],cap)]
        while self.db.solve(assumptions=[l for l in ass if l!=1]):
            model = self.db.get_model()
            self.values = {key:lo+bisect_right(range(hi-lo),True,
                           key=lambda j:model[key+j-1]>0)
                           for key,(lo,hi) in []}
            self.values = {key:lo+sum(model[i-1]>0 for i in range(key,key+hi-lo))
                           for key,(lo,hi) in self.dom.items()}
            prev = self.lazy
            for z in self.parts:
                if not fits(trim(tuple(self.val(y) for y in z)),5,self.q):
                    self.repair(z,5,self.q)
            if self.lazy==prev:
                rows = [tuple(self.val(y) for y in z) for z in self.h[1:]]
                ds = [tuple(self.val(y) for y in z) for z in self.ds]
                assert all(fits(trim(z),5,self.q) for z in rows+ds)
                assert rows[0]==rows[0][::-1]
                assert all(a<=b for a,b in zip(rows[-1],cap))
                assert all(all(x<=y for x,y in zip(b,a)) for a,b in zip(ds,ds[1:]))
                return rows
        return None

def moncap(q,exps):
    box = tuple(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    D = len(ci(5,q))-1
    cap = [0]*(D-2)
    for m in box:
        if any(all(i<=j for i,j in zip(e,m)) for e in exps):
            cap[D-sum(m)] += 1
    return tuple(cap)
'''
(work/"flag.py").write_text(sat_src)
import sys
sys.path.insert(0,str(work))
from flag import *
from random import Random
rng = Random(4961)
for q,k in ((1,2),(0,7)):
    F = Flag(q,k)
    cubics = [m for m in product(*(range(d) for d in (2,)*q+(3,)*(5-q))) if sum(m)==3]
    for j in range(8):
        es = sorted(cubics,reverse=True)[:k] if j==0 else rng.sample(cubics,k)
        cap = moncap(q,es)
        rows = F.solve(cap)
        assert rows is not None, (q,es,cap)
        if j==0:
            print("lex control: q, cubic exponents, cap, passing chain",q,es,cap,rows)
    print("q, controls passed, learned conditional systems:",q,8,F.lazy,flush=True)
    F.close()
```
