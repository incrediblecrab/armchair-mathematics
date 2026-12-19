```python
from itertools import combinations as cb, permutations
from collections import Counter
from functools import lru_cache
from threading import Timer
from math import comb
from time import monotonic
from pysat.solvers import Solver

# Independent h<=4 closure: one exact SAT query per triple orbit, using
# the unprojected Euler polynomial, with no case split on line heights.
E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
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
    anc=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)): anc.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in anc):
        assert len(anc)==1
        reps.append((t,*anc[0]))
cov=[(x,y) for x in F for y in F if rk[y]==rk[x]+1 and sub(x,y)]
pairs=[(x,y,x&y,cl[x|y]) for x,y in cb(F,2) if not sub(x,y) and not sub(y,x)]
atoms=[(p,h,[s for s in F if sub(p,s) and sub(s,h) and rk[s]==rk[p]+1])
       for p in F for h in F if sub(p,h) and rk[h]>=rk[p]+2]

def test(rep,capQ):
    t,A,X,G=rep
    lo={s:0 for s in F}; hi={s:0 if rk[s]<=1 else 8 if s==E else 4 for s in F}
    for s,k in [(E,8),(A,2),*zip(t,[3]*3),*zip(X,[1]*3),*zip(G,[4]*3)]: lo[s]=hi[s]=k
    while True:
        old=sum(hi[s]-lo[s] for s in F)
        for x,y,i,j in pairs:
            lo[j]=max(lo[j],lo[x]+lo[y]-hi[i]); lo[i]=max(lo[i],lo[x]+lo[y]-hi[j])
            hi[x]=min(hi[x],hi[i]+hi[j]-lo[y]); hi[y]=min(hi[y],hi[i]+hi[j]-lo[x])
        for x,y in cov: hi[x]=min(hi[x],hi[y]); lo[y]=max(lo[y],lo[x])
        for p,h,ss in atoms:
            k=len(ss)-1; v=sum(lo[s] for s in ss)
            lo[p]=max(lo[p],(v-hi[h]+k-1)//k); lo[h]=max(lo[h],v-k*hi[p])
            rem=hi[h]+k*hi[p]-v
            for s in ss: hi[s]=min(hi[s],lo[s]+rem)
        assert all(lo[s]<=hi[s] for s in F)
        if old==sum(hi[s]-lo[s] for s in F): break
    cnf=[[1]]; n=1
    def fresh():
        nonlocal n
        n+=1; return n
    def add(*ls):
        a=set(ls)
        if 1 not in a and not any(-i in a for i in a): cnf.append(list(a-{-1}))
    @lru_cache(None)
    def b(s,k): return 1 if k<=lo[s] else -1 if k>hi[s] else fresh()
    @lru_cache(None)
    def both(x,y):
        if x>y: return both(y,x)
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        z=fresh(); add(-x,-y,z); add(-z,x); add(-z,y); return z
    def eq(s,k): return both(b(s,k),-b(s,k+1))
    @lru_cache(None)
    def card(seq,k):
        if k<=0: return 1
        if k>len(seq): return -1
        return -both(-card(seq[:-1],k),-both(seq[-1],card(seq[:-1],k-1)))
    def seq(ss,a): return tuple(sorted(b(s,k) for s in ss for k in range(a+1,hi[s]+1)))
    for s in F:
        for k in range(lo[s]+2,hi[s]+1): add(-b(s,k),b(s,k-1))
    for x,y in cov:
        for k in range(lo[x],hi[x]+1): add(-b(x,k),b(y,k))
    for x,y,i,j in pairs:
        if hi[x]+hi[y]<=lo[i]+lo[j]: continue
        for a in range(lo[x],hi[x]+1):
            for d in range(max(lo[y],lo[i]+lo[j]-a+1),hi[y]+1):
                for v in range(lo[i],min(hi[i],a+d-lo[j]-1)+1):
                    add(-b(x,a),-b(y,d),b(i,v+1),b(j,a+d-v))
    for p,h,ss in atoms:
        for a in range(lo[p],hi[p]+1):
            q=seq(ss,a)
            for k in range(lo[h],hi[h]+1): add(b(p,a+1),b(h,k+1),-card(q,k-a+1))
    cost=Counter({1:35})
    for h in H: cost[b(h,4)]-=1
    for r in R:
        cost[b(r,3)]-=4; cost[b(r,4)]-=9
        for h in H:
            if sub(r,h): cost[both(b(r,3),b(h,4))]+=1
    def c2(x): return x*(x-1)//2
    for l in L:
        for d in range(max(2,lo[l]),hi[l]+1):
            for B in [E]+[h for h in H if sub(l,h)]:
                rr=[r for r in R if sub(l,r) and sub(r,B)]
                q=seq(rr,d); k=len(rr)-1
                for hb in range(max(lo[B],d),hi[B]+1):
                    flag=both(eq(l,d),eq(B,hb))
                    if flag==-1: continue
                    for v in range(min(hb-d,len(q))+1):
                        on=both(flag,both(card(q,v),-card(q,v+1)))
                        cost[on]+=(1 if B!=E else -1)*sum((j-1)*c2(
                            hb-d-v-k*(d-j)-int(B==E)) for j in range(2,d+1))
    const=cost.pop(1,0); cost.pop(-1,None)
    for i in list(cost):
        if i<0: const+=cost[i]; cost[-i]-=cost.pop(i)
    terms=[]
    for i,w in cost.items():
        if w<0: const+=w; terms.append((-i,-w))
        if w>0: terms.append((i,w))
    cap=capQ-const
    if cap<0: return "UNSAT arithmetic"
    blocks=[{min(cap+1,w):i} for i,w in sorted(terms,key=lambda a:-a[1])]
    while len(blocks)>1:
        layer=[]
        for j in range(0,len(blocks)-1,2):
            a,c=blocks[j:j+2]
            out={k:fresh() for k in sorted({min(cap+1,x+y) for x in [0,*a] for y in [0,*c] if x+y})}
            for x,i in a.items(): add(-i,out[x])
            for y,i in c.items(): add(-i,out[y])
            for x,i in a.items():
                for y,jj in c.items(): add(-i,-jj,out[min(cap+1,x+y)])
            layer.append(out)
        if len(blocks)%2: layer.append(blocks[-1])
        blocks=layer
    if blocks and cap+1 in blocks[0]: add(-blocks[0][cap+1])
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        clock=Timer(3,sol.interrupt); clock.start()
        try: answer=sol.solve_limited(expect_interrupt=True)
        finally: clock.cancel()
    return {True:"relaxed SAT",False:"UNSAT",None:"timeout"}[answer]
start=monotonic(); totals=Counter()
for i,rep in enumerate(reps):
    result=test(rep,0)
    totals[result]+=1
    if result not in ("UNSAT","UNSAT arithmetic"): print(i,"Q<=0:",result,"Q<0:",test(rep,-1),flush=True)
print("h<=4, unrestricted integral line heights, Q<=0:",dict(totals),"elapsed",round(monotonic()-start,1))
```
