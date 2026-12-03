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

def le(a,b): return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))
def grow(h):
    return min(h,default=0)>=0 and (not h or h[0]==1) and all(y<=M(i,x) for i,(x,y) in enumerate(zip(h,h[1:])))

def L(h): return h[1] if len(h)>1 else 0
def Q(h): return h[2] if len(h)>2 else 0

@cache
def ht(e,n): return next(t for t in range(e+1) if comb(e-t+1,2)<=n)

def eff(h,v,q):
    e=L(h)
    return e,max(0,q-v+e,ht(e,Q(h)))

@cache
def fits(h,v,q):
    u=U(v,q)
    if len(h)>len(u) or any(x>y for x,y in zip(h,u)): return False
    for z in (h,tr(lk(h,u))):
        if not grow(z): return False
        if not z: continue
        ev=eff(z,v,q)
        if ev!=(v,q) and not fits(z,*ev): return False
    return True

def codim(a,b,r,sym):
    assert 0<=r<=min(a,b)
    return comb(a-r+1,2) if sym else (a-r)*(b-r)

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
        ev=eff(h,v,q)
        if ev!=(v,q):
            if h in gs(*ev,s): out.add(h)
            continue
        for p in range(1,s):
            amb=(v-1,max(0,q-1)) if p==1 else (v,q)
            ys=[y for y in gs(v,q,s-p) if le(y,h) and fits(
                tr(tuple(a-b for a,b in zip(h,(0,)*p+y))),*amb)]
            if not ys: break
            for i in range(1,(s-p)//2+1):
                r=min(y[i] for y in ys)-1
                if codim(h[i],h[s-p-i],r,2*i==s-p)<h[p]: break
            else:
                N=comb(v+1,2)-Q(h)
                if p==1 and q<2 and N>=2 and h not in gs(v,2,s) and min(L(y) for y in ys)>v-N: break
                continue
            break
        else: out.add(h)
    return frozenset(out)

@cache
def subok(x,g,q):
    return min(x)>=0 and fits(tr(x),5,q) and fits(tr(x),*eff(g,5,q))

@cache
def special(f,d,q,pencil):
    # d is the reversed increment, hence a cyclic quotient of G_g.
    # Choose the prior general hyperplane in W_j avoiding the special g.
    # The reflected intersection is a quotient of G_g too.
    s=len(f)-1; diff=d[::-1]
    pool=[]
    for g in gs(5,q,s):
        if not le(g,f) or not le(diff,g) or not subok(d,g,q): continue
        o=tuple(a-b for a,b in zip(g,diff))
        if not subok(o,g,q): continue
        if pencil:
            rev=tuple(a+b-c for a,b,c in zip(f,diff,g))[::-1]
            if not subok(rev,f,q) or not subok(o,f,q): continue
        pool.append(g)
    return tuple(pool)

class Flag:
    def __init__(self,q,k):
        self.q,self.k=q,k
        u=U(5,q); s=self.s=len(u)-4
        self.db=Solver(name="cadical195"); self.db.add_clause([1])
        self.n=1; self.dom={}; self.tags=set(); self.H=[]; self.B=[]; self.O=[]
        self.G=sorted(gs(5,q,s)); self.sel={}
        for j in range(1,k+1):
            h=[(0,1)]+[self.var(min(u[i],j*u[s-i])) for i in range(1,s)]+[(0,j)]
            if j==1:
                for f in self.G:
                    w=self.var(1)[0]; self.sel[f]=w
                    for x,n in zip(h,f):
                        self.cl(-w,self.ge(x,n)); self.cl(-w,-self.ge(x,n+1))
                self.cl(*self.sel.values()); d=h[::-1]
            else:
                d=[(0,1)]+[self.var(min(u[i],u[s-i])) for i in range(1,s)]+[(0,0)]
                o=[(0,1)]+[self.var(min(u[i],u[s-i])) for i in range(1,s)]+[(0,0)]
                for i in range(s+1):
                    self.add(self.H[-1][i],d[s-i],h[i]); self.add(o[i],d[s-i],self.H[0][i])
                    for n in range(1,self.bounds(d[i])[1]+1):
                        self.cl(-self.ge(d[i],n),self.ge(self.B[-1][i],n))
                self.O.append(o); self.base(o,5,q,()); self.base(d,5,q,())
                for f,w in self.sel.items():
                    sub=[g for g in self.G if le(g,f)]
                    for i in range(1,s//2+1):
                        low=min(g[i] for g in sub)
                        self.rankcut(h,i,low-1,j,[w])
                        # If two general cubics have the same span of order-i
                        # derivatives, write G(P,...) = F(TP,...) on degree-i
                        # blocks modulo ann(F)_i. Equal spans give equal
                        # kernels since s-i >= i. T slides between disjoint
                        # i-blocks by symmetry. So does every polynomial in T.
                        # If s >= 2i+1, a disjoint spare block lets one swap
                        # any inside slot with an outside one; thus P(T)F is
                        # fully symmetric. It is killed by the CI since a
                        # block can be placed outside all three relation slots.
                        # A nonscalar T has a nonzero polynomial of rank at
                        # most floor(f_i/2) (spectral projection or nilpotent
                        # power). The resulting form has ranks <= f_p for
                        # p <= s-i by placing the block outside those p slots.
                        if j==2 and 2*i<s and s-i>=3 and 2*low>f[i]:
                            self.cl(-w,self.ge(h[s-i],f[i]+1))
            self.H.append(h); self.B.append(d); self.base(h,5,q,())

    def var(self,n):
        if not n: return (0,0)
        t=self.n+1; self.n+=n; self.dom[t]=n
        for i in range(t+1,self.n+1): self.db.add_clause([-i,i-1])
        return (t,0)

    def ge(self,x,n):
        t,c=x
        if t<0: return -self.ge((-t,0),c-n+1)
        n-=c
        return 1 if n<=0 else -1 if n>self.dom.get(t,0) else t+n-1

    def bounds(self,x):
        t,c=x; l=self.dom.get(abs(t),0)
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

    def rankcut(self,h,i,r,j,guard):
        s=self.s; ng=[-l for l in guard]
        for a in range(r+1,self.bounds(h[i])[1]+1):
            if 2*i==s:
                if comb(a-r+1,2)<j: self.cl(*ng,self.ge(h[i],a+1))
            else:
                b=r+(j-1)//(a-r)
                self.cl(*ng,self.ge(h[i],a+1),self.ge(h[s-i],b+1))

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

    def vals(self,x): return tuple(self.values.get(t,0)+c for t,c in x)

    def strengthen(self,z,e,nq,g):
        g=tuple(sorted(set(g)-{1})); tag=(tuple(z),e,nq,g)
        if tag in self.tags: self.repair(z,e,nq,g)
        else:
            self.tags.add(tag); self.base(z,e,nq,g)

    def repair(self,x,v,q,g):
        for z in self.sides(x,U(v,q)):
            a=tr(self.vals(z))
            if not a: continue
            e,nq=eff(a,v,q)
            if (v,q)==(e,nq) or fits(a,e,nq): continue
            gg=list(g)
            if len(z)>1: gg.extend([self.ge(z[1],e),-self.ge(z[1],e+1)])
            if nq>max(0,q-v+e): gg.append(-self.ge(z[2],comb(e-nq+2,2)))
            self.strengthen(z,e,nq,gg)

    def solve(self,cap):
        assert len(cap)==self.s+1
        ass=[-self.ge(y,c+1) for y,c in zip(self.H[-1],cap)]
        while self.db.solve(assumptions=[l for l in ass if l!=1]):
            m=self.db.get_model()
            self.values={t:sum(m[i-1]>0 for i in range(t,t+l)) for t,l in self.dom.items()}
            self.values.update({-t:-x for t,x in self.values.items()})
            before=len(self.tags)
            for x in self.H+self.B+self.O:
                if not fits(tr(self.vals(x)),5,self.q): self.repair(x,5,self.q,())
            if len(self.tags)!=before: continue
            f=self.vals(self.H[0]); ev=eff(f,5,self.q)
            assert f in self.sel
            for x in self.B[1:]+self.O:
                if not fits(tr(self.vals(x)),*ev): self.strengthen(x,*ev,[self.sel[f]])
            if len(self.tags)!=before: continue
            rows=list(map(self.vals,self.H))
            for j in range(2,self.k+1):
                ds=self.B[j-1]; d=self.vals(ds); h=rows[j-1]
                pool=special(f,d,self.q,j==2)
                assert f in pool
                for i in range(1,self.s//2+1):
                    r=min(g[i] for g in pool)-1
                    if codim(h[i],h[self.s-i],r,2*i==self.s)>=j: continue
                    tag=('drop',j,i,f,d)
                    assert tag not in self.tags
                    self.tags.add(tag)
                    guard=[self.sel[f]]
                    for x,n in zip(ds,d):
                        guard.extend([self.ge(x,n),-self.ge(x,n+1)])
                    self.rankcut(self.H[j-1],i,r,j,guard)
            if len(self.tags)==before:
                assert le(rows[-1],cap)
                for j in range(1,self.k):
                    d=self.vals(self.B[j])
                    assert tuple(y-x for x,y in zip(rows[j-1],rows[j]))==d[::-1]
                    assert le(d,self.vals(self.B[j-1]))
                return rows
        return None

def candidates(q,t):
    u,v=U(5,0),U(5,1)
    for i,j,n in product(range(31),range(46),range(52)):
        o=104-t-i-j-n
        if not 0<=o<=45: continue
        a=(1,5,15,i,j,n,o,t-q,q,0,0)
        if a==(1,5,15,25,29,27,16,6,1,0,0): continue
        b=lk(a,u)
        if not grow(tr(a)) or not grow(tr(b)): continue
        g=tr(lk(b[:-1],v) if q else a)
        if fits(g,5,q): yield a,g[:8-q]

def classify(F,cc):
    good=[]; bad=[]; by=Counter(); ex=None
    for t,a,g in sorted(cc,key=lambda z:(z[0],z[2])):
        if any(le(w,g) for w in good): by[t,True]+=1; continue
        if any(le(g,w) for w in bad): by[t,False]+=1; continue
        rows=F.solve(g)
        if rows is None:
            bad=[v for v in bad if not le(v,g)]+[g]; by[t,False]+=1
        else:
            w=rows[-1]
            for i in range(1,F.s):
                lo,hi=0,w[i]
                while lo<hi:
                    mid=(lo+hi)//2
                    rr=F.solve(w[:i]+(mid,)+w[i+1:])
                    if rr is None: lo=mid+1
                    else: rows=rr; w=rows[-1]; hi=w[i]
            good=[v for v in good if not le(w,v)]+[w]; by[t,True]+=1
            if ex is None: ex=(t,a,g,rows)
    return [(t,by[t,True],by[t,False]) for t in sorted(set(x[0] for x in cc))],good,ex

rng=Random(5501); start=monotonic()
for q,k,ts in [(1,2,range(7,12)),(0,7,range(7,12))]+[(0,t,[t]) for t in range(8,12)]:
    F=Flag(q,k)
    box=list(product(*(range(d) for d in (2,)*q+(3,)*(5-q))))
    cub=sorted((m for m in box if sum(m)==3),reverse=True)
    mask={e:{m for m in box if le(e,m)} for e in cub}
    systems=list(combinations(cub,k)) if q else [cub[:k]]+[rng.sample(cub,k) for _ in range(80)]
    controls=set()
    for es in systems:
        cnt=Counter(sum(m) for m in set.union(*(mask[e] for e in es)))
        controls.add(tuple(cnt[F.s+3-i] for i in range(F.s+1)))
    for cap in sorted(controls):
        assert F.solve(cap) is not None,("monomial control rejected",q,k,cap)
    print("q,k, monomial controls passed, distinct caps:",q,k,len(systems),len(controls),flush=True)
    cc=[(t,a,g) for t in ts for a,g in candidates(q,t)]
    counts,cover,ex=classify(F,cc)
    print("q,k; (t,pass,fail) on prechecked superset:",q,k,counts,flush=True)
    print("terminal cover:",sorted(cover),"example:",ex,flush=True)
    print("elapsed",round(monotonic()-start,1),flush=True)
    F.db.delete()
```
