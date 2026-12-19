```python
from functools import cache
from itertools import product, combinations
from collections import Counter
from math import comb
from random import Random
from time import monotonic
from pysat.solvers import Solver

@cache
def U(v,q):
    u=(1,)
    for d in (2,)*q+(3,)*(v-q):
        u=tuple(sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1))
    return u

@cache
def M(i,n):
    if not n or not i: return 5 if n else 0
    z=0
    for j in range(i,0,-1):
        if not n: break
        t=j
        while comb(t+1,j)<=n: t+=1
        n-=comb(t,j); z+=comb(t+1,j+1)
    return z-int(i>=2)

def tr(h):
    j=len(h)
    while j and h[j-1]==0: j-=1
    return tuple(h[:j])

def lk(h,u):
    assert len(h)<=len(u)
    return tuple(x-y for x,y in zip(u,(h+(0,)*(len(u)-len(h)))[::-1]))

def grow(h):
    return min(h,default=0)>=0 and (not h or h[0]==1) and all(y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def L(h): return h[1] if len(h)>1 else 0
def Q(h): return h[2] if len(h)>2 else 0
def le(a,b): return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))

@cache
def ht(e,n):
    return next(a for a in range(e+1) if comb(e-a+1,2)<=n)

@cache
def fits(h,v,q):
    u=U(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)): return False
    for z in (h,tr(lk(h,u))):
        if not grow(z): return False
        if not z: continue
        e=L(z); nq=max(0,q-v+e,ht(e,Q(z)))
        if (e,nq)!=(v,q) and not fits(z,e,nq): return False
    return True

@cache
def gs(v,q,s):
    u=U(v,q)
    if s>=len(u): return frozenset()
    if s<=1: return frozenset([(1,)*(s+1)])
    out=set()
    for mid in product(*(range(1,min(u[i],u[s-i])+1) for i in range(1,s//2+1))):
        a=(1,)+mid
        h=a+(a[::-1] if s%2 else a[-2::-1])
        if not fits(h,v,q): continue
        e=L(h); nq=max(0,q-v+e,ht(e,Q(h)))
        if (e,nq)!=(v,q):
            if h in gs(e,nq,s): out.add(h)
            continue
        ys=[y for y in gs(v,q,s-1) if le(y,h) and
            fits(tr(tuple(a-b for a,b in zip(h,(0,)+y))),v-1,max(0,q-1))]
        if not ys: continue
        for p in range(1,(s-1)//2+1):
            a,b=h[p:p+2]; r=min(y[p] for y in ys)-1
            if r>=0 and (comb(a-r+1,2) if 2*p+1==s else (a-r)*(b-r))<=e-1: break
        else:
            N=comb(e+1,2)-Q(h)
            if q<2 and N>=2 and h not in gs(v,2,s) and min(L(y) for y in ys)>e-N: continue
            out.add(h)
    return frozenset(out)

# An order-encoded variable is (signed block start, affine constant).
class Flag:
    def __init__(self,q,k):
        self.q,self.k=q,k
        u=U(5,q); s=self.s=len(u)-4
        self.db=Solver(name="cadical195"); self.db.add_clause([1])
        self.n=1; self.doms={}; self.tags=set()
        self.H=[]; self.B=[]; self.O=[]
        G=sorted(gs(5,q,s))
        minrank=[min(g[i] for g in G) for i in range(s+1)]
        for j in range(1,k+1):
            h=[(0,1)]+[self.var(min(u[i],j*u[s-i])) for i in range(1,s)]+[(0,j)]
            if j==1:
                selectors=[]
                for g in G:
                    w=self.var(1)[0]; selectors.append(w)
                    for x,n in zip(h,g):
                        self.cl(-w,self.ge(x,n)); self.cl(-w,-self.ge(x,n+1))
                self.cl(*selectors); d=h[::-1]
            else:
                d=[(0,1)]+[self.var(min(u[i],u[s-i])) for i in range(1,s)]+[(0,0)]
                o=[(0,1)]+[self.var(min(u[i],u[s-i])) for i in range(1,s)]+[(0,0)]
                for i in range(s+1):
                    self.add(self.H[-1][i],d[s-i],h[i])
                    self.add(o[i],d[s-i],self.H[0][i])
                    for n in range(1,self.bounds(d[i])[1]+1):
                        self.cl(-self.ge(d[i],n),self.ge(self.B[-1][i],n))
                self.O.append(o); self.base(o,5,q,()); self.base(d,5,q,())
                # The j-dimensional space of catalecticants has no nonzero
                # element of rank below minrank[i], even at special cubics.
                for i in range(1,s//2+1):
                    r=minrank[i]-1
                    for a in range(r+1,self.bounds(h[i])[1]+1):
                        if 2*i==s:
                            if comb(a-r+1,2)<j: self.cl(self.ge(h[i],a+1))
                        else:
                            b=r+(j-1)//(a-r)
                            self.cl(self.ge(h[i],a+1),self.ge(h[s-i],b+1))
            self.H.append(h); self.B.append(d); self.base(h,5,q,())

    def var(self,hi):
        if not hi: return (0,0)
        t=self.n+1; self.n+=hi; self.doms[t]=hi
        for l in range(t+1,self.n+1): self.db.add_clause([-l,l-1])
        return (t,0)

    def ge(self,x,n):
        t,c=x
        if t<0: return -self.ge((-t,0),c-n+1)
        n-=c
        return 1 if n<=0 else -1 if n>self.doms.get(t,0) else t+n-1

    def bounds(self,x):
        t,c=x; l=self.doms.get(abs(t),0)
        return (c-l,c) if t<0 else (c,c+l)

    def cl(self,*ls):
        a=set(ls)
        if 1 in a or any(-l in a for l in a): return
        a.discard(-1); self.db.add_clause(list(a))

    def add(self,x,y,z):
        a,b=self.bounds(x); c,d=self.bounds(y)
        for i in range(a,b+1):
            for j in range(c,d+1):
                self.cl(-self.ge(x,i),-self.ge(y,j),self.ge(z,i+j))
                self.cl(self.ge(x,i+1),self.ge(y,j+1),-self.ge(z,i+j+1))

    def sides(self,x,u):
        xx=list(x[:len(u)])+[(0,0)]*max(0,len(u)-len(x))
        return xx,[(-t,a-c) for a,(t,c) in zip(u,xx[::-1])]

    def base(self,x,v,q,g):
        ng=[-l for l in g]; u=U(v,q)
        for y in x[len(u):]:
            self.cl(*ng,self.ge(y,0)); self.cl(*ng,-self.ge(y,1))
        for z in self.sides(x,u):
            for i,(y,c) in enumerate(zip(z,u)):
                self.cl(*ng,self.ge(y,0)); self.cl(*ng,-self.ge(y,c+1))
                if i+1<len(z):
                    a,b=self.bounds(y)
                    for n in range(max(a,0),min(b,c)+1):
                        self.cl(*ng,self.ge(y,n+1),-self.ge(z[i+1],M(i,n)+1))

    def vals(self,x):
        return tuple(self.values.get(t,0)+c for t,c in x)

    def strengthen(self,z,e,nq,g):
        g=tuple(sorted(set(g)-{1})); tag=(tuple(z),e,nq,g)
        if tag in self.tags: self.repair(z,e,nq,g)
        else:
            self.tags.add(tag); self.base(z,e,nq,g)

    def repair(self,x,v,q,g):
        for z in self.sides(x,U(v,q)):
            a=tr(self.vals(z))
            if not a: continue
            e=L(a); nq=max(0,q-v+e,ht(e,Q(a)))
            if (v,q)==(e,nq) or fits(a,e,nq): continue
            gg=list(g)
            if len(z)>1: gg.extend([self.ge(z[1],e),-self.ge(z[1],e+1)])
            if nq>max(0,q-v+e): gg.append(-self.ge(z[2],comb(e-nq+2,2)))
            self.strengthen(z,e,nq,gg)

    def solve(self,cap):
        ass=[-self.ge(y,c+1) for y,c in zip(self.H[-1],cap)]
        while self.db.solve(assumptions=[l for l in ass if l!=1]):
            m=self.db.get_model()
            self.values={t:sum(m[i-1]>0 for i in range(t,t+l)) for t,l in self.doms.items()}
            self.values.update({-t:-x for t,x in self.values.items()})
            before=len(self.tags)
            for x in self.H+self.B+self.O:
                if not fits(tr(self.vals(x)),5,self.q): self.repair(x,5,self.q,())
            first=self.H[0]; a=self.vals(first); e=L(a); nq=max(0,self.q-5+e,ht(e,Q(a)))
            if (e,nq)!=(5,self.q):
                gg=[self.ge(first[1],e),-self.ge(first[1],e+1)]
                if nq>max(0,self.q-5+e): gg.append(-self.ge(first[2],comb(e-nq+2,2)))
                for x in self.B[1:]+self.O:
                    if not fits(tr(self.vals(x)),e,nq): self.strengthen(x,e,nq,gg)
            if len(self.tags)==before:
                rows=list(map(self.vals,self.H)); bs=list(map(self.vals,self.B)); os=list(map(self.vals,self.O))
                assert rows[0] in gs(5,self.q,self.s) and le(rows[-1],cap)
                assert all(fits(tr(x),5,self.q) for x in rows+bs+os)
                assert all(fits(tr(x),e,nq) for x in bs[1:]+os)
                for j in range(1,len(rows)):
                    diff=tuple(y-x for x,y in zip(rows[j-1],rows[j]))
                    assert diff==bs[j][::-1] and le(bs[j],bs[j-1])
                    assert os[j-1]==tuple(x-y for x,y in zip(a,diff))
                return rows
        return None

def candidates(q):
    u=U(5,0); v=U(5,1)
    for t,i,j,n in product(range(7,12),range(31),range(46),range(52)):
        o=104-t-i-j-n
        if not 0<=o<=45: continue
        a=(1,5,15,i,j,n,o,t-q,q,0,0)
        if a==(1,5,15,25,29,27,16,6,1,0,0): continue
        b=lk(a,u)
        if not grow(tr(a)) or not grow(tr(b)): continue
        g=tr(lk(b[:-1],v) if q else a)
        if fits(g,5,q): yield t,a,g[:8-q]

rng=Random(5501); start=monotonic()
for q,k in ((1,2),(0,7)):
    F=Flag(q,k); box=list(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub=sorted((m for m in box if sum(m)==3),reverse=True)
    mask={e:{m for m in box if le(e,m)} for e in cub}
    systems=list(combinations(cub,2)) if q else [cub[:7]]+[rng.sample(cub,7) for _ in range(100)]
    controls=set()
    for es in systems:
        cnt=Counter(sum(m) for m in set.union(*(mask[e] for e in es)))
        controls.add(tuple(cnt[F.s+3-i] for i in range(F.s+1)))
    for cap in sorted(controls): assert F.solve(cap) is not None,("control failed",q,cap)
    print("q, monomial systems, distinct controls passed:",q,len(systems),len(controls),flush=True)
    yes=[]; no=[]; by=Counter(); eg={}
    for t,a,g in sorted(candidates(q),key=lambda z:(z[0],z[2])):
        if any(le(w,g) for w in yes): by[t,True]+=1; continue
        if any(le(g,w) for w in no): by[t,False]+=1; continue
        rr=F.solve(g)
        if rr is None:
            no=[x for x in no if not le(x,g)]+[g]; by[t,False]+=1
            eg.setdefault(False,(t,a,g))
        else:
            w=rr[-1]
            for i in range(1,F.s):
                lo,hi=0,w[i]
                while lo<hi:
                    mid=(lo+hi)//2
                    zz=F.solve(w[:i]+(mid,)+w[i+1:])
                    if zz is None: lo=mid+1
                    else: rr=zz; w=rr[-1]; hi=w[i]
            yes=[x for x in yes if not le(w,x)]+[w]; by[t,True]+=1
            eg.setdefault(True,(t,a,g,rr))
    print("q; t, pass, fail AFTER height-aware CI cap precheck:",
          q,[(t,by[t,True],by[t,False]) for t in range(7,12)])
    print("first examples:",eg)
    print("terminal cover:",sorted(yes))
    print("elapsed",round(monotonic()-start,1),flush=True)
    F.db.delete()
```
