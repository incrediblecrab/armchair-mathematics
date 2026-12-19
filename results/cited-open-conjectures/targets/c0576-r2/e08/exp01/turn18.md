```python
# Audit h=4,5 with a corrected atom-packing guard. In the previous SAT
# encodings, z(P)<=a was not sufficient when the tested cap k was <a.
# Activate a packing row ONLY at z(P)=a. Do not reuse the previous UNSATs.
from itertools import combinations as cb, permutations, product
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from fractions import Fraction
from math import comb
from pysat.solvers import Solver
from scipy.optimize import linprog
import numpy as np

E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def label(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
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
cov=[(x,y) for x in F for y in F if rk[y]==rk[x]+1 and sub(x,y)]
pair=[(x,y,x&y,cl[x|y]) for x,y in cb(F,2) if not sub(x,y) and not sub(y,x)]
at=[]; intervals=[]
for p in F:
    for B in F:
        if rk[B]-rk[p]<2 or not sub(p,B): continue
        mid=[g for g in F if g not in (p,B) and sub(p,g) and sub(g,B)]
        atoms=[s for s in mid if rk[s]==rk[p]+1]
        at.append((p,B,atoms))
        intervals.append((p,B,mid,atoms,np.array([[int(sub(s,g)) for s in atoms] for g in mid])))
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}
def c2(x): return x*(x-1)//2
def score(z):
    V=4096-sum(z[h]**4 for h in H); Q=35-sum(comb(z[h],4) for h in H)
    for r in R:
        c=z[r]; x=8-sum(z[h] for h in rh[r]); y=len(rh[r])-1
        V-=4*x*c**3+3*y*c**4
        Q+=(1-x-y*c)*comb(c,3)+y*comb(c,4)
    for l in L:
        d=z[l]
        if not d: continue
        x=8-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        def vterm(x,y): return 6*x*x*d*d+8*x*y*d**3+3*y*y*d**4
        V-=vterm(x,y); Q-=sum((t-1)*c2(x+y*t-1) for t in range(2,d+1))
        for h in lh[l]:
            ss=[r for r in lr[l] if sub(r,h)]; u=z[h]-sum(z[r] for r in ss); v=len(ss)-1
            V+=vterm(u,v); Q+=sum((t-1)*c2(u+v*t) for t in range(2,d+1))
    return V,Q
def box(fixed,h):
    lo={s:0 for s in F}; hi={s:0 if rk[s]<=1 else 8 if s==E else h for s in F}
    for s,k in [(E,8),*fixed.items()]: lo[s]=hi[s]=k
    while True:
        old=sum(hi[s]-lo[s] for s in F)
        for x,y,i,j in pair:
            lo[j]=max(lo[j],lo[x]+lo[y]-hi[i]); lo[i]=max(lo[i],lo[x]+lo[y]-hi[j])
            hi[x]=min(hi[x],hi[i]+hi[j]-lo[y]); hi[y]=min(hi[y],hi[i]+hi[j]-lo[x])
        for x,y in cov: hi[x]=min(hi[x],hi[y]); lo[y]=max(lo[y],lo[x])
        for p,B,ss in at:
            k=len(ss)-1; v=sum(lo[s] for s in ss)
            lo[p]=max(lo[p],(v-hi[B]+k-1)//k); lo[B]=max(lo[B],v-k*hi[p])
            rem=hi[B]+k*hi[p]-v
            for s in ss: hi[s]=min(hi[s],lo[s]+rem)
        if any(lo[s]>hi[s] for s in F): return
        if old==sum(hi[s]-lo[s] for s in F): return lo,hi

def solve(lo,hi,h,seconds):
    clauses=[[1]]; n=1
    def new():
        nonlocal n
        n+=1; return n
    def add(*ls):
        ss=set(ls)
        if 1 not in ss and not any(-i in ss for i in ss): clauses.append(list(ss-{-1}))
    @lru_cache(None)
    def b(s,k): return 1 if k<=lo[s] else -1 if k>hi[s] else new()
    @lru_cache(None)
    def both(x,y):
        if x>y: return both(y,x)
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        z=new(); add(-x,-y,z); add(-z,x); add(-z,y); return z
    def eq(s,k): return both(b(s,k),-b(s,k+1))
    @lru_cache(None)
    def card(seq,k):
        if k<=0: return 1
        if k>len(seq): return -1
        return -both(-card(seq[:-1],k),-both(seq[-1],card(seq[:-1],k-1)))
    def thresholds(ss,a):
        return tuple(sorted(b(s,k) for s in ss for k in range(a+1,hi[s]+1)))
    for s in F:
        for k in range(lo[s]+1,hi[s]+1):
            b(s,k)
            if k>lo[s]+1: add(-b(s,k),b(s,k-1))
    for x,y in cov:
        for k in range(lo[x]+1,hi[x]+1): add(-b(x,k),b(y,k))
    for x,y,i,j in pair:
        if hi[x]+hi[y]<=lo[i]+lo[j]: continue
        for a in range(lo[x],hi[x]+1):
            for d in range(max(lo[y],lo[i]+lo[j]-a+1),hi[y]+1):
                for v in range(lo[i],min(hi[i],a+d-lo[j]-1)+1):
                    add(-b(x,a),-b(y,d),b(i,v+1),b(j,a+d-v))
    for p,B,ss in at:
        for a in range(lo[p],hi[p]+1):
            seq=thresholds(ss,a); fixed=seq.count(1); seq=tuple(i for i in seq if i!=1)
            for k in range(max(lo[B],a),min(hi[B],a+fixed+len(seq)-1)+1):
                add(-eq(p,a),b(B,k+1),-card(seq,k-a+1-fixed))
    add(*(b(s,h) for s in H))
    cost=Counter({1:35})
    for s in H:
        for j in range(4,hi[s]+1): cost[b(s,j)]-=comb(j-1,3)
    for r in R:
        for j in range(3,hi[r]+1):
            w=comb(j-1,2); cost[b(r,j)]+=w*(j-7)
            for s in rh[r]:
                for k in range(j+1,hi[s]+1): cost[both(b(r,j),b(s,k))]+=w
    for l in L:
        for d in range(max(2,lo[l]),hi[l]+1):
            e=eq(l,d)
            for B,rr,sign in [(E,lr[l],-1)]+[(s,[r for r in lr[l] if sub(r,s)],1) for s in lh[l]]:
                seq=thresholds(rr,d); k=len(rr)-1
                for hb in range(max(lo[B],d),hi[B]+1):
                    flag=both(e,eq(B,hb))
                    if flag==-1: continue
                    for v in range(min(hb-d,len(seq))+1):
                        on=both(flag,both(card(seq,v),-card(seq,v+1)))
                        cost[on]+=sign*sum((t-1)*c2(hb-d-v-k*(d-t)-int(B==E)) for t in range(2,d+1))
    const=cost.pop(1,0); cost.pop(-1,None)
    for i in list(cost):
        if i<0: const+=cost[i]; cost[-i]-=cost.pop(i)
    terms=[]
    for i,c in cost.items():
        if c<0: const+=c; terms.append((-i,-c))
        if c>0: terms.append((i,c))
    bound=-1-const
    if bound<0: return "UNSAT arithmetic",0
    blocks=[{min(c,bound+1):i} for i,c in sorted(terms,key=lambda a:-a[1])]
    while len(blocks)>1:
        layer=[]
        for j in range(0,len(blocks)-1,2):
            a,d=blocks[j:j+2]
            keys={min(bound+1,x+y) for x in [0,*a] for y in [0,*d] if x+y}
            out={k:new() for k in keys}
            for x,i in a.items(): add(-i,out[x])
            for y,i in d.items(): add(-i,out[y])
            for x,i in a.items():
                for y,jj in d.items(): add(-i,-jj,out[min(bound+1,x+y)])
            layer.append(out)
        if len(blocks)%2: layer.append(blocks[-1])
        blocks=layer
    if blocks and bound+1 in blocks[0]: add(-blocks[0][bound+1])
    separations=0
    with Solver(name='g4',bootstrap_with=clauses) as sol:
        clock=Timer(seconds,sol.interrupt); clock.start()
        try:
            while True:
                ret=sol.solve_limited(expect_interrupt=True)
                if ret is not True: return ('UNSAT' if ret is False else 'timeout'),separations
                pos={i for i in sol.get_model() if i>0}
                z={s:lo[s]+sum(b(s,k) in pos for k in range(lo[s]+1,hi[s]+1)) for s in F}
                V,Q=score(z)
                assert Q==const+sum(w for i,w in terms if (i in pos if i>0 else -i not in pos)) and Q<0
                rejected=False
                for P,B,mid,atoms,M in intervals:
                    cap=z[B]-z[P]; w=np.array([z[g]-z[P] for g in mid])
                    if w.sum()<=cap: continue
                    dual=linprog(-w,A_ub=M.T,b_ub=np.ones(len(atoms)),method="highs")
                    if -dual.fun<=cap+1e-8:
                        primal=linprog(np.ones(len(atoms)),A_ub=-M,b_ub=-w,method="highs")
                        q=[Fraction(float(x)).limit_denominator(10000) for x in primal.x]
                        assert min(q)>=0 and sum(q)<=cap and all(sum(v for v,s in zip(q,atoms) if sub(s,g))>=z[g]-z[P] for g in mid)
                        continue
                    q=[Fraction(float(x)).limit_denominator(10000) for x in dual.x]
                    assert min(q)>=0 and all(sum(v for v,g in zip(q,mid) if sub(s,g))<=1 for s in atoms)
                    assert sum(q)>=1 and sum(v*(z[g]-z[P]) for v,g in zip(q,mid))>cap
                    cut=[b(P,z[P]+1),b(B,z[B]+1)]+[-b(g,z[g]) for v,g in zip(q,mid) if v]
                    sol.add_clause([i for i in cut if i!=-1]); separations+=1; rejected=True
                if not rejected:
                    print("certified nef negative",V,Q,{label(s):k for s,k in z.items() if k},flush=True)
                    return ("BIG NEGATIVE" if V>0 else "negative nonbig"),separations
        finally: clock.cancel()

start=monotonic(); total=Counter()
for h in (4,5):
    for idx,(t,A,X,G) in enumerate(reps):
        for x in product(range(1,4),repeat=3):
            for a in range(max(u+v for u,v in cb(x,2)),min(h,sum(x)-1)+1):
                for g in product(*(range(a+3-v,h+1) for v in x)):
                    if sum(g)>8+2*a: continue
                    dom=box(dict([(A,a),*zip(t,(3,3,3)),*zip(X,x),*zip(G,g)]),h)
                    if dom is None: total[h,"empty"]+=1; continue
                    if monotonic()-start>258: total[h,"not started"]+=1; continue
                    out,ncuts=solve(*dom,h,1.8)
                    total[h,out]+=1; total[h,"cuts"]+=ncuts
        if idx in (0,6,12,18): print("h,orbit",h,idx,dict(total),"seconds",round(monotonic()-start,1),flush=True)
print("corrected totals",dict(total))
```
