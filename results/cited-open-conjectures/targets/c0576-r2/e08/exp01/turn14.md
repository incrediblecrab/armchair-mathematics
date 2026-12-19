```python
from itertools import combinations as cb, permutations, product
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from fractions import Fraction
from math import comb
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={mask((i,j,i^j)) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left); left-={tuple(sorted(g[x] for x in t)) for g in grp}
    an=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)): an.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in an): reps.append((t,*an[0]))
pairs=[(x,y,x&y,cl[x|y]) for x,y in cb(F,2) if not sub(x,y) and not sub(y,x)]
cov=[(x,y) for x in F for y in F if rk[y]==rk[x]+1 and sub(x,y)]
xx,yy,ii,jj=np.array(pairs).T; cx,cy=np.array(cov).T
at=[(p,b,[s for s in F if sub(p,s) and sub(s,b) and rk[s]==rk[p]+1])
    for p in F for b in F if sub(p,b) and rk[b]>=rk[p]+2]
ap=np.array([p for p,b,ss in at]); ab=np.array([b for p,b,ss in at]); ku=np.array([len(ss)-1 for p,b,ss in at])
ss=np.array(sum((s for _,__,s in at),[])); off=np.r_[0,np.cumsum(ku[:-1]+1)]
basehi=np.array([0 if rk[s]<=1 or cl[s]!=s else 8 if s==E else 6 for s in range(256)])
def box(fixed,base=None):
    if base is None: lo=np.zeros(256,dtype=int); hi=basehi.copy()
    else: lo,hi=(a.copy() for a in base)
    for s,c in fixed.items():
        if not lo[s]<=c<=hi[s]: return
        lo[s]=hi[s]=c
    while True:
        before=(hi-lo).sum()
        a=lo[xx]+lo[yy]
        np.maximum.at(lo,jj,a-hi[ii]); np.maximum.at(lo,ii,a-hi[jj])
        a=hi[ii]+hi[jj]
        np.minimum.at(hi,xx,a-lo[yy]); np.minimum.at(hi,yy,a-lo[xx])
        np.minimum.at(hi,cx,hi[cy]); np.maximum.at(lo,cy,lo[cx])
        v=np.add.reduceat(lo[ss],off)
        np.maximum.at(lo,ap,(v-hi[ab]+ku-1)//ku); np.maximum.at(lo,ab,v-ku*hi[ap])
        np.minimum.at(hi,ss,lo[ss]+np.repeat(hi[ab]+ku*hi[ap]-v,ku+1))
        if (hi<lo).any(): return
        if before==(hi-lo).sum(): return lo,hi
def branches():
    for idx,(t,A,X,G) in enumerate(reps):
        stab=[g for g in grp if {g[r] for r in t}==set(t)]
        for vs in ((3,3,3),*sorted(set(permutations((3,3,4))))):
            val=dict(zip(t,vs))
            if vs!=min(tuple(val[g[x]] for x in t) for g in stab): continue
            stab1=[g for g in stab if all(val[g[x]]==val[x] for x in t)]
            e=sum(vs)-8
            for x in product(*(range(e,c+1) for c in vs)):
                for a in range(max(u+v for u,v in cb(x,2)),min(6,sum(x)-e)+1):
                    for gg in product(*(range(a+c-d,7) for c,d in zip(vs,x))):
                        if sum(gg)>8+2*a: continue
                        ds=dict([(E,8),(A,a),*zip(t,vs),*zip(X,x),*zip(G,gg)])
                        key=tuple(ds[s] for s in (*X,*G))
                        if key!=min(tuple(ds[g[s]] for s in (*X,*G)) for g in stab1): continue
                        stab2=[g for g in stab1 if all(ds[g[s]]==ds[s] for s in (*X,*G))]
                        base=box(ds)
                        if base is None: continue
                        poss={T for T in H if base[1][T]>=6}
                        must=sorted(T for T in poss if base[0][T]==6)
                        if must: poss={must[0]}
                        while poss:
                            T=min(poss); poss-={g[T] for g in stab2}
                            dom=box({T:6},base)
                            if dom is not None: yield idx,vs,T,dom
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}
def c2(x): return x*(x-1)//2
def full(z):
    V=4096-sum(z[h]**4 for h in H); Q=35-sum(comb(z[h],4) for h in H)
    for r in R:
        c=z[r]; x=8-sum(z[h] for h in rh[r]); y=len(rh[r])-1
        V-=4*x*c**3+3*y*c**4
        Q+=(1-x-y*c)*comb(c,3)+y*comb(c,4)
    for l in L:
        d=z[l]
        if not d: continue
        x=8-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        uv=[(z[h]-sum(z[r] for r in lr[l] if sub(r,h)),sum(sub(r,h) for r in lr[l])-1) for h in lh[l]]
        def vol(u,v): return 6*u*u*d*d+8*u*v*d**3+3*v*v*d**4
        V-=vol(x,y)-sum(vol(u,v) for u,v in uv)
        Q-=sum((t-1)*(c2(x+y*t-1)-sum(c2(u+v*t) for u,v in uv)) for t in range(2,d+1))
    return V,Q
def solve(dom,T,limit):
    lo,hi=(a.tolist() for a in dom)
    cnf=[[1]]; n=1; bits={}
    def new():
        nonlocal n
        n+=1; return n
    def add(*ls):
        a=set(ls)
        if 1 not in a and not any(-i in a for i in a): cnf.append(list(a-{-1}))
    def b(s,k):
        if k<=lo[s]: return 1
        if k>hi[s]: return -1
        if (s,k) not in bits: bits[s,k]=new()
        return bits[s,k]
    @lru_cache(None)
    def both(x,y):
        if x>y: return both(y,x)
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        z=new(); add(-x,-y,z); add(-z,x); add(-z,y); return z
    @lru_cache(None)
    def card(seq,k):
        if k<=0: return 1
        if k>len(seq): return -1
        return -both(-card(seq[:-1],k),-both(seq[-1],card(seq[:-1],k-1)))
    for s in F:
        for k in range(lo[s]+1,hi[s]+1):
            b(s,k)
            if k>lo[s]+1: add(-b(s,k),b(s,k-1))
    for x,y in cov:
        for k in range(lo[x]+1,hi[x]+1): add(-b(x,k),b(y,k))
    for x,y,i,j in pairs:
        if hi[x]+hi[y]<=lo[i]+lo[j]: continue
        for a in range(lo[x],hi[x]+1):
            for d in range(max(lo[y],lo[i]+lo[j]-a+1),hi[y]+1):
                for v in range(lo[i],min(hi[i],a+d-lo[j]-1)+1):
                    add(-b(x,a),-b(y,d),b(i,v+1),b(j,a+d-v))
    for p,B,atoms in at:
        for a in range(lo[p],hi[p]+1):
            seq=[b(s,k) for s in atoms for k in range(a+1,hi[s]+1)]
            fixed=seq.count(1); seq=tuple(sorted(i for i in seq if i!=1))
            for k in range(lo[B],min(hi[B],a+fixed+len(seq)-1)+1):
                add(b(p,a+1),b(B,k+1),-card(seq,k-a+1-fixed))
    # A saturated exterior increment depends only on the intersection with T,
    # and remains saturated on every higher exterior flat.
    ev={}
    for s in F:
        I=s&T
        if I==s: continue
        if hi[s]-lo[I]<2: ev[s]=-1; continue
        if lo[s]-hi[I]>=2: ev[s]=1; continue
        f=new(); ev[s]=f
        for a in range(lo[I],hi[I]+1):
            add(-b(I,a),b(I,a+1),-f,b(s,a+2))
            add(-b(I,a),b(I,a+1),f,-b(s,a+2))
    for x,y in cov:
        if x in ev: add(-ev[x],ev[y])
    costs=Counter()
    def emit(w,*lits):
        if not w: return
        a=1
        for u in lits: a=both(a,u)
        if a!=-1: costs[a]+=w
    def fun(f,s,fn):
        emit(fn(lo[s]),f)
        for k in range(lo[s]+1,hi[s]+1): emit(fn(k)-fn(k-1),f,b(s,k))
    def bil(f,x,y,w):
        if not w: return
        for k in range(1,hi[x]+1):
            for j in range(1,hi[y]+1): emit(w,f,b(x,k),b(y,j))
    # Baseline is rank-four signed Euler in T with internal a=7.
    emit(20)
    for r in R:
        if sub(r,T): fun(1,r,lambda u:-comb(u,3))
    for l in L:
        if not sub(l,T): continue
        for j in range(2,hi[l]+1):
            u=b(l,j); emit((j-1)*(j-6),u)
            for r in lr[l]:
                if sub(r,T):
                    for k in range(j+1,hi[r]+1): emit(j-1,u,b(r,k))
    for s,f in ev.items():
        I=s&T
        if s==E or f==-1 or rk[s]!=max(1,rk[I])+1: continue
        if rk[s]==4:
            fun(f,I,lambda u:-c2(u))
            for l in L:
                if sub(l,I): fun(f,l,c2)
        elif rk[s]==3:
            rr=[r for r in lr[I] if sub(r,T)]
            fun(f,I,lambda u:-u*(5+(len(rr)-1)*u))
            for r in rr: bil(f,I,r,1)
        elif rk[s]==2:
            # Expand the upper rank-three minor's Euler polynomial.
            # Cross-terms cancel since each pair of atoms has a unique join.
            emit(-10,f)
            for h in lh[s]: fun(f,h&T,c2)
            for r in lr[s]:
                hs=rh[r]; x=r&T
                fun(f,x,lambda u:5*u+(len(hs)-1)*c2(u+1))
                for h in hs: bil(f,x,h&T,-1)
    const=costs.pop(1,0)
    for i in list(costs):
        if i<0: const+=costs[i]; costs[-i]-=costs.pop(i)
    terms=[]
    for i,w in costs.items():
        if w<0: const+=w; terms.append((-i,-w))
        if w>0: terms.append((i,w))
    cap=-1-const
    if cap<0: return 'UNSAT arithmetic',None
    blocks=[{min(w,cap+1):i} for i,w in sorted(terms,key=lambda a:-a[1])]
    while len(blocks)>1:
        layer=[]
        for j in range(0,len(blocks)-1,2):
            a,d=blocks[j:j+2]
            out={k:new() for k in sorted({min(cap+1,x+y) for x in [0,*a] for y in [0,*d] if x+y})}
            for x,i in a.items(): add(-i,out[x])
            for y,i in d.items(): add(-i,out[y])
            for x,i in a.items():
                for y,jj0 in d.items(): add(-i,-jj0,out[min(cap+1,x+y)])
            layer.append(out)
        if len(blocks)%2: layer.append(blocks[-1])
        blocks=layer
    if blocks and cap+1 in blocks[0]: add(-blocks[0][cap+1])
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        clock=Timer(limit,sol.interrupt); clock.start()
        try: answer=sol.solve_limited(expect_interrupt=True)
        finally: clock.cancel()
        if answer is not True: return ('UNSAT' if answer is False else 'timeout'),None
        pos=set(i for i in sol.get_model() if i>0)
        z={s:lo[s]+sum(b(s,k) in pos for k in range(lo[s]+1,hi[s]+1)) for s in F}
        V,Q=full(z)
        assert Q==const+sum(w for i,w in terms if (i in pos if i>0 else -i not in pos)),(V,Q,const,T)
        return ('negative relaxed, big' if V>0 else 'negative relaxed, nonbig'),(V,Q,{lab(s):k for s,k in z.items() if k})

start=monotonic(); stats=Counter(); samples=Counter()
jobs=sorted(branches(),key=lambda z:(max(z[1])!=4,z[0],z[1],z[2]))
for j,(idx,vs,T,dom) in enumerate(jobs):
    profile=tuple(sorted(vs))
    if monotonic()-start>258:
        stats[profile,"not started"]+=1; continue
    result,ex=solve(dom,T,1.3)
    stats[profile,result]+=1
    if ex and samples[profile,result]<1:
        print("first",result,"job",j,idx,vs,lab(T),ex,flush=True)
        samples[profile,result]+=1
    if j%40==39: print("jobs",j+1,"summary",dict(stats),"seconds",round(monotonic()-start,1),flush=True)
print("final",dict(stats),"seconds",round(monotonic()-start,1))
```
