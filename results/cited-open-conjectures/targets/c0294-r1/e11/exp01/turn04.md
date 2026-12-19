```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction as F
from math import comb
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix, Rational, linsolve

# For an ordered end cycle P, put each backward arc Q_j -> P_(i+1)
# in its charge color col(P_i)=col(Q_(j+1)). Q may be several cycles.
# In each active color a its cells are a full rectangle A_a x D_a
# (P predecessors, Q successors), since |A_a|+|D_a| <= 3.
# The backward edges themselves are the disjoint rectangles
# succ(A_a) x pred(D_a), disjoint in BOTH row and column supports.
# For distinct colors a,d, at least one of A_a x D_d or A_d x D_a
# consists wholly of backward edges: otherwise the two forward edges
# and two diagonal backward edges reconnect the factor with fewer cycles.
# This works also for different Q cycles (three cycles become two).
# A wholly backward rectangle lies in ONE backward rectangle, label k.
# Orient a->d for that obligation, so f(a)=g(d)=k, k not in {a,d}.
# f(a)=g(a) is impossible: an actual backward edge would have equal colors.
def obligations(s):
    pairs=list(combinations(range(s),2))
    ans=[]
    for bits in product(range(2),repeat=len(pairs)):
        edges=[(d,a) if flip else (a,d) for (a,d),flip in zip(pairs,bits)]
        # A transitive triangle forces f(a)=g(b)=g(c)=f(b).
        if any((a,c) in edges for a,b in edges for d,c in edges if b==d):
            continue
        if s==2: continue  # no third active label
        ans.append(tuple(edges))
    return ans
print("admissible active-color tournaments",[(s,len(obligations(s))) for s in range(1,6)])
# With 3 active colors, each obligation has the unique third label.
# All A_a are contained in different succ(A_k), so by total size these
# are equalities; likewise D_a = pred(D_l). Hence P uses precisely those
# 3 colors equally often, and the active vertices in Q are whole cycles.
# There are <=6 backward edges. With a single complementary cycle this
# case is impossible (15 vertices would use only three classes).

def partitions(n,lo=3):
    if not n:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p
def lower(t,others):
    # 2 sum_P x = t(15-t) - missing edges - 2*backward.
    m=2*min(t,15-t,5)
    normal=(t*(15-t)-m)//2-2
    if t not in (3,6): return normal
    # In the exceptional case the complementary active class counts are
    # all equal to b=1 or 2, the sum t/3+b being <=3.
    cand=[normal]
    for b in range(1,4-t//3):
        if any(sum(ss)==3*b for k in range(1,len(others)+1)
               for ss in combinations(others,k)):
            cand.append((t*(15-t)-6)//2-t*b)
    return min(cand)
ends=set()
for ps in partitions(15):
    if len(ps)<2: continue
    for i,t in enumerate(ps):
        for j,u in enumerate(ps):
            if i==j: continue
            ends.add((t,u,lower(t,ps[:i]+ps[i+1:]),
                          lower(u,ps[:j]+ps[j+1:])))
print("opposite-end sum tests",sorted((t,u,l,h) for t,u,l,h in ends if t<=u))

def balance(groups,forced):
    x=[-6]*15
    free=[0]*15
    out=[0]*15
    for v in range(15):
        for u in range(v):
            if u//3==v//3: continue
            g,h=groups[u],groups[v]
            if (g,h) in forced: a,b=u,v
            elif (h,g) in forced: a,b=v,u
            else:
                a,b=(u,v) if x[u]<=x[v] else (v,u)
                free[a]|=1<<b
            x[a]+=1; out[a]|=1<<b
    while True:
        done=False
        for a in range(15):
            pred={a:None}; q=[a]
            for v in q:
                for u in range(15):
                    if u in pred or not (free[v]>>u&1): continue
                    pred[u]=v
                    if x[u]+2<=x[a]:
                        x[u]+=1; x[a]-=1
                        while u!=a:
                            v=pred[u]
                            free[v]^=1<<u; free[u]|=1<<v
                            out[v]^=1<<u; out[u]|=1<<v
                            u=v
                        done=True; break
                    q.append(u)
                if done: break
            if done: break
        if not done: break
    assert x==[m.bit_count()-6 for m in out]
    for k in range(-6,7):
        U={v for v in range(15) if x[v]>k}
        while True:
            V=U|{u for v in U for u in range(15) if free[v]>>u&1}
            if V==U: break
            U=V
        assert all(x[v]>=k for v in U)
    return tuple(sorted(x)),tuple(out)

def hist(s): return tuple(sum(abs(x)==j for x in s) for j in range(7))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
real={}; hall=set(); counts=Counter()
for kind,i,d in [('H',1,0),('H',2,1),('H',3,2),('Z',0,0)]:
    def row(cap):
        return [(a,cap-a-e,e) for e in range(min(cap,d)+1) for a in range(cap-e+1)]
    for f in row(3-i):
        for rest in combinations_with_replacement(row(3),4):
            rows=(f,)+rest
            if sum(t[2] for t in rows)!=d: continue
            A,B=(sum(t[j] for t in rows) for j in (0,1))
            if A>B or (not i and (not A or f>rest[0])): continue
            groups=sum(([0]*a+[1]*b+[3]*e+([2]*i if j==0 else [])
                        for j,(a,b,e) in enumerate(rows)),[])
            s,out=balance(groups,{(1,0),(1,2),(2,0)})
            counts[kind]+=1
            if i:
                hall.add(s)
                hall.add(tuple(-x for x in s[::-1]))
            real[hist(s)]=(kind,tuple(groups),out)
print("template counts",counts,"distinct actual failure histograms",len(real))
hc=np.cumsum(np.array(sorted(hall)),axis=1)
hc=hc[[not np.any(np.all(hc>=v,axis=1)&np.any(hc>v,axis=1)) for v in hc]]
seed=(0,1,4,11,17,35,34)
def subs(j,slots,bud,bal,sc):
    if not j:
        if not bal:
            s=tuple(sorted(sc+(0,)*slots))
            if s>=tuple(-x for x in s[::-1]): yield s
        return
    for n in range(min(slots,bud//seed[j])+1):
        for a in range(n+1):
            b=bal+j*(2*a-n)
            if abs(b)<=(j-1)*(slots-n):
                yield from subs(j-1,slots-n,bud-n*seed[j],b,sc+(-j,)*(n-a)+(j,)*a)
seedstats=Counter()
for s in subs(6,15,39,0,()):
    old=dot(hist(s),(0,1,4,11,22,35,34))
    hal=np.any(np.all(np.cumsum(s)<=hc,axis=1))
    end=any(-sum(s[:t])>=l and sum(s[-u:])>=h for t,u,l,h in ends)
    seedstats[old>=40,bool(hal),end]+=1
print("seed by (new, Hall possible, opposite ends possible)",seedstats)

def conv(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): a[i+j]+=x*y
    return a
def rootrows(r):
    ps=[[comb(a,j)*comb(r-a,3-j) for j in range(4)] for a in range(r+1)]
    pp={(a,b):conv(ps[a],ps[b]) for a in range(r+1) for b in range(a,r+1)}
    for a in range(r//2+1):
        for b in range(a,r+1):
            for c in range(max(b,r-a-b),(2*r-a-b)//2+1):
                e=2*r-a-b-c
                q=conv(pp[a,b],pp[c,e])
                yield (a,b,c,e),(q[6],)+tuple(q[6-i]+q[6+i] for i in range(1,7))
# Candidate from the relaxed LP, in units of 1/39. It is discrete convex,
# so a group's minimum cost at fixed size and sum is given by equalizing.
W=(0,0,120,320,520,780,1560)
assert all(W[i+1]-W[i]>=W[i]-W[i-1] for i in range(1,6))
def eq(n,s):
    if not n: return 0 if not s else 10**8
    if abs(s)>6*n: return 10**8
    k,j=divmod(abs(s),n)
    return (n-j)*W[k]+(j*W[k+1] if j else 0)
emin=min((eq(t,a)+eq(u,b)+eq(15-t-u,a-b),t,u,a,b)
         for t,u,l,h in ends for a in range(l,6*t+1) for b in range(h,6*u+1))
print("candidate: min Hall",F(min(dot(W,hist(s)) for s in hall),39),
      "min opposite ends",F(emin[0],39),emin[1:])
best=F(-1); total=0
for r in range(12,53):
    den=comb(r,3)**4
    m=-1
    for a,h in rootrows(r):
        total+=1
        val=15*dot(W,h)
        if val>m: m,key,row=val,a,h
    mean=F(m,39*den)
    if mean>best: best,br,bkey,brow=mean,r,key,tuple(F(15*x,den) for x in row)
    if r in (12,20,32,52): print("candidate max mean",r,key,mean)
print("prefix rows",total,"worst",br,bkey,best,"margin",40-best)

# Exact dual certificate for the unrestricted nonnegative-charge LP.
# Add unit columns for nonnegativity slack. Floats select a basis only.
H=sorted(real); cols=H+[tuple(int(i==j) for i in range(7)) for j in range(7)]
z=linprog([-1]*len(H)+[0]*7,A_eq=np.array(cols,dtype=float).T,
          b_eq=[float(v) for v in brow],bounds=(0,None),method='highs')
assert z.success
ix=np.where(z.x>1e-8)[0]
M=Matrix([cols[j] for j in ix]).T
sol,=linsolve((M,Matrix([Rational(v.numerator,v.denominator) for v in brow])))
assert all(y>=0 for y in sol)
bound=0
for j,y in zip(ix,sol):
    if j<len(H):
        bound+=40*y
        print("actual dual row: multiplier",y,"hist",H[j],"kind/groups/masks",real[H[j]])
    else: print("nonnegativity slack",j-len(H),y)
print("exact lower bound",bound,"matches candidate?",F(bound)==best)
```
