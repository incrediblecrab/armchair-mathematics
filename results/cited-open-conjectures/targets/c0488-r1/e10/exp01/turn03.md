```python
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import comb
from random import Random
from time import monotonic
from pysat.solvers import Solver

@cache
def ci(v,q):
    u = [1]
    for d in (2,)*q + (3,)*(v-q):
        u = [sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1)]
    return tuple(u)

@cache
def M(i,n):
    if n == 0: return 0
    if i == 0: return 5
    a = 0
    for j in range(i,0,-1):
        if not n: break
        t = j
        while comb(t+1,j) <= n: t += 1
        n -= comb(t,j)
        a += comb(t+1,j+1)
    return a - (i>=2)

def trim(h):
    j = len(h)
    while j and h[j-1]==0: j-=1
    return tuple(h[:j])

def growth(h):
    return not any(x<0 for x in h) and (not any(h) or h[0]==1) and all(
        y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def link(h,u):
    assert len(h)<=len(u)
    return tuple(a-b for a,b in zip(u,(tuple(h)+(0,)*(len(u)-len(h)))[::-1]))

@cache
def fits(h,v,q):
    u = ci(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)): return False
    for z in (h,trim(link(h,u))):
        if not growth(z): return False
        if not z: continue
        e = z[1] if len(z)>1 else 0
        z2 = z[2] if len(z)>2 else 0
        nq = max(0,q-v+e,int(z2<comb(e+1,2)))
        if (e,nq)!=(v,q) and not fits(z,e,nq): return False
    return True

class Flag:
    def __init__(self,q,k):
        self.q,self.k = q,k
        u = ci(5,q)
        self.s = s = len(u)-4
        self.db = Solver(name='cadical195')
        self.db.add_clause([1])
        self.n = 1
        self.dom = {}
        self.tags = set()
        self.rows,self.ds = [],[]
        for j in range(1,k+1):
            h,d = [],[]
            for i in range(s+1):
                h.append(self.const(j if i==s else 1) if i in (0,s)
                         else self.var(min(u[i],j*u[s-i])))
                d.append(self.const(1) if i==0 else self.const(int(j==1)) if i==s
                         else self.var(min(u[i],u[s-i])))
            for i in range(s+1):
                self.addsum(self.rows[-1][i] if j>1 else self.const(0),d[s-i],h[i])
                if j>1: self.le(d[i],self.ds[-1][i])
                if j==1: self.le(h[i],h[s-i])
            self.rows.append(h)
            self.ds.append(d)
            for x in (h,d): self.base(x,5,q,())

    def const(self,c): return (0,0,c)

    def var(self,hi):
        if not hi: return self.const(0)
        key = self.n+1
        self.n += hi
        self.dom[key] = hi
        for l in range(key+1,self.n+1): self.db.add_clause([-l,l-1])
        return (key,1,0)

    def bounds(self,v):
        key,sg,c = v
        hi = self.dom.get(key,0)
        return (c,c+hi) if sg>=0 else (c-hi,c)

    def ge(self,v,t):
        key,sg,c = v
        if not key: return 1 if c>=t else -1
        if sg==-1: return -self.ge((key,1,0),c-t+1)
        n = t-c
        return 1 if n<=0 else -1 if n>self.dom[key] else key+n-1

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

    def sides(self,x,v,q):
        u = ci(v,q)
        xx = list(x[:len(u)])+[self.const(0)]*max(0,len(u)-len(x))
        return xx,[(key,-sg,a-c) for a,(key,sg,c) in zip(u,xx[::-1])]

    def base(self,x,v,q,g):
        ng = tuple(-l for l in g)
        u = ci(v,q)
        for y in x[len(u):]:
            self.clause(*ng,-self.ge(y,1))
            self.clause(*ng,self.ge(y,0))
        for z in self.sides(x,v,q):
            for i,(y,cap) in enumerate(zip(z,u)):
                self.clause(*ng,self.ge(y,0))
                self.clause(*ng,-self.ge(y,cap+1))
                if i+1<len(z):
                    lo,hi = self.bounds(y)
                    for n in range(max(lo,0),min(hi,cap)+1):
                        self.clause(*ng,self.ge(y,n+1),-self.ge(z[i+1],M(i,n)+1))

    def val(self,v):
        key,sg,c = v
        return sg*self.values[key]+c if key else c

    def repair(self,x,v,q,g=()):
        for z in self.sides(x,v,q):
            zv = trim(tuple(map(self.val,z)))
            if not zv: continue
            e = zv[1] if len(zv)>1 else 0
            z2 = zv[2] if len(zv)>2 else 0
            inh = max(0,q-v+e)
            nq = max(inh,int(z2<comb(e+1,2)))
            if (v,q)==(e,nq) or fits(zv,e,nq): continue
            gg = list(g)
            if len(z)>1: gg += [self.ge(z[1],e),-self.ge(z[1],e+1)]
            if nq>inh: gg.append(-self.ge(z[2],comb(e+1,2)))
            gg = tuple(sorted(set(gg)-{1}))
            tag = (tuple(z),e,nq,gg)
            if tag not in self.tags:
                self.tags.add(tag)
                self.base(z,e,nq,gg)
            else:
                self.repair(z,e,nq,gg)

    def solve(self,cap):
        if any(c<0 for c in cap): return
        ass = [-self.ge(y,c+1) for y,c in zip(self.rows[-1],cap)]
        while self.db.solve(assumptions=[l for l in ass if l!=1]):
            model = self.db.get_model()
            self.values = {key:sum(model[i-1]>0 for i in range(key,key+hi))
                           for key,hi in self.dom.items()}
            prev = len(self.tags)
            for z in self.rows+self.ds:
                if not fits(trim(tuple(map(self.val,z))),5,self.q):
                    self.repair(z,5,self.q)
            if len(self.tags)==prev:
                rows = [tuple(map(self.val,z)) for z in self.rows]
                ds = [tuple(map(self.val,z)) for z in self.ds]
                assert all(fits(trim(z),5,self.q) for z in rows+ds)
                assert rows[0]==rows[0][::-1] and le(rows[-1],cap)
                assert all(le(b,a) for a,b in zip(ds,ds[1:]))
                last = (0,)*len(rows[0])
                for j,(row,d) in enumerate(zip(rows,ds),1):
                    assert tuple(y-x for x,y in zip(last,row))==d[::-1] and row[-1]==j
                    last = row
                return rows

def le(x,y): return all(a<=b for a,b in zip(x,y))

def candidates(q):
    U,V = ci(5,0),ci(5,1)
    old = (1,5,15,25,29,27,16,6,1,0,0)
    for t in range(7,12):
        for i,j,l in product(range(31),range(46),range(52)):
            n = 104-t-i-j-l
            if not 0<=n<=45: continue
            a = (1,5,15,i,j,l,n,t-q,q,0,0)
            b = link(a,U)
            if a!=old and growth(a) and growth(b):
                g = link(b[:-1],V) if q else a
                yield t,a,b,g

rng = Random(4961)
start = monotonic()
for q,k in ((1,2),(0,7)):
    F = Flag(q,k)
    box = tuple(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub = sorted((m for m in box if sum(m)==3),reverse=True)
    controls = list(combinations(cub,2)) if q else [cub[:k]]+[rng.sample(cub,k) for _ in range(30)]
    masks = {e:{m for m in box if le(e,m)} for e in cub}
    caps = set()
    for es in controls:
        cnt = Counter(sum(m) for m in set.union(*(masks[e] for e in es)))
        cap = tuple(cnt[len(ci(5,q))-1-i] for i in range(F.s+1))
        caps.add(cap)
    for cap in sorted(caps):
        assert F.solve(cap) is not None,("monomial control rejected",q,cap)
    print("q, monomial controls passed, distinct caps, elapsed:",q,len(controls),len(caps),round(monotonic()-start,1),flush=True)

    raw = Counter()
    cc = []
    for t,a,b,g in candidates(q):
        raw[t]+=1
        if fits(trim(g),5,q):
            cc.append((t,a,g[:F.s+1]))
    print("q, raw paired-growth counts, after CI cap precheck:",q,sorted(raw.items()),
          sorted(Counter(t for t,a,g in cc).items()),flush=True)
    good,bad = [],[]
    ok,no = Counter(),Counter()
    for t,a,g in sorted(cc,key=lambda z:(z[0],z[2])):
        if any(le(w,g) for w in good): ok[t]+=1; continue
        if any(le(g,w) for w in bad): no[t]+=1; continue
        rows = F.solve(g)
        if rows is None:
            bad = [w for w in bad if not le(w,g)]+[g]
            no[t]+=1
            if sum(no.values())==1: print("first flag exclusion:",q,t,a,g,flush=True)
        else:
            w = rows[-1]
            for i in range(1,F.s):
                lo,hi = 0,w[i]
                while lo<hi:
                    mid = (lo+hi)//2
                    rr = F.solve(w[:i]+(mid,)+w[i+1:])
                    if rr is None: lo=mid+1
                    else: rows=rr; w=rows[-1]; hi=w[i]
            good = [z for z in good if not le(w,z)]+[w]
            ok[t]+=1
            if sum(ok.values())==1: print("first passing target and chain:",q,t,a,g,rows,flush=True)
    print("q; pass by t; fail by t after cap precheck; minimal witnesses found; elapsed:",
          q,sorted(ok.items()),sorted(no.items()),len(good),round(monotonic()-start,1),flush=True)
    if len(good)<=12: print("covering terminal rows:",good,flush=True)
    if len(bad)<=12: print("maximal failed caps:",bad,flush=True)
    F.db.delete()
```
