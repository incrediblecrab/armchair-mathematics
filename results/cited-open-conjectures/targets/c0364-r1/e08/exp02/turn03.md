```python
import itertools as it
import numpy as np
from collections import Counter
from functools import lru_cache

# For nu=lambda+(2^8), increasing a positive lambda gap preserves every
# tableau, and gaps >=2 are indistinguishable. First project the family
# "exactly three" by support; refine a support only if its minimum needs it.
def cost(g):
    run=ans=0
    for v in g:
        run=0 if v else run+1
        ans+=run
    return ans

def gaps(x): return tuple(a-b for a,b in zip(x,x[1:]))
def part(g): return tuple(sum(g[r:]) for r in range(8))

@lru_cache(None)
def options(u,prev,g):
    ans=[]
    for a in range(7):
        if a and u[a]>=u[a-1]: continue
        v=list(u); v[a]+=1
        if v[0]>4: continue
        for b in range(a+1):
            if b and v[b]>=v[b-1]: continue
            if prev:
                p,q=prev
                if g==0 and (a<=p or b<=q): continue
                if g==1 and a<=q: continue
            t=v.copy(); t[b]+=1
            if t[0]<=4: ans.append((tuple(t),(a,b)))
    return ans

@lru_cache(None)
def counts(g):
    states={((0,)*8,None):1}
    for r in range(8):
        nxt=Counter()
        for (u,p),n in states.items():
            for z in options(u,p,g[r-1] if r else 2): nxt[z]+=n
        states=nxt
    out=Counter()
    for (u,p),n in states.items(): out[u]+=n
    return out

mus=[t[::-1] for t in it.combinations_with_replacement(range(5),8)
     if t[0]==0 and t[-1]==4 and sum(t)==16 and cost(gaps(t))<=9]
surv=[]; coarse=Counter(); fine=Counter(); minimum=10**9; arg=None
for s in it.product(range(2),repeat=7):
    G=cost(s)
    if G>9: continue
    for m in mus:
        if cost(gaps(m))+2*G>13: continue
        d=list(it.accumulate(x-2 for x in m))[:-1]
        if max(d)<4 or len(set(d))==1: continue
        c=counts(s)[m]
        coarse[min(c,4)]+=1
        if c<minimum: minimum=c; arg=s,m
        if c>3: continue
        for g in it.product(*[(1,2) if v else (0,) for v in s]):
            v=counts(g)[m]; fine[min(v,4)]+=1
            if v==3: surv.append((g,m))
print("all-2: support/content counts by min(4,lower bound)",sorted(coarse.items()),
      "minimum",minimum,"at",arg,"refined cells",sorted(fine.items()),
      "exactly-three cells before Horn filtering",len(surv),surv[:3],flush=True)

# Generate Horn inequalities from the LR rule, independently of any
# temporary files. Project each unit Weyl equation onto clipped gaps:
# on its interval the exact sum is at most 3. Off the interval the Horn
# slacks are nondecreasing (I[t]<=K[t]); 20 suffices for all lower bounds.
@lru_cache(None)
def lr2(A,B,C):
    if any(a>c for a,c in zip(A,C)) or sum(A)+sum(B)!=sum(C):return 0
    cells=[(r,c) for r in range(len(A)) for c in reversed(range(A[r],C[r]))]
    used=[0]*len(B); T={}
    def rec(t):
        if t==len(cells):return 1
        r,c=cells[t]; z=0
        for l in range(1+T.get((r-1,c),-1),1+min(r,T.get((r,c+1),r))):
            if used[l]==B[l] or (l and used[l]>=used[l-1]):continue
            used[l]+=1;T[r,c]=l;z+=rec(t+1);used[l]-=1;del T[r,c]
            if z>=2:return 2
        return z
    return rec(0)

Ilist=[]; Jlist=[]; Klist=[]; rank=[]
for r in range(1,8):
    ss=list(it.combinations(range(8),r))
    P={s:tuple(reversed([u-h for h,u in enumerate(s)])) for s in ss}
    by={}
    for s in ss:by.setdefault(sum(P[s]),[]).append(s)
    for t,I in enumerate(ss):
        for J in ss[t:]:
            for K in by.get(sum(P[I])+sum(P[J]),()):
                if lr2(P[I],P[J],P[K])!=1:continue
                for X,Y in ([(I,J)] if I==J else [(I,J),(J,I)]):
                    assert all(x<=k for x,k in zip(X,K))
                    Ilist.append(X);Jlist.append(Y);Klist.append(K);rank.append(r)
assert len(rank)==8499
def indicator(rows):
    x=np.zeros((len(rows),8),np.int16)
    for t,row in enumerate(rows):x[t,list(row)]=1
    return x
A=(indicator(Ilist)-indicator(Klist)).cumsum(axis=1)[:,:7].astype(np.int16)
B=indicator(Jlist)
rk=np.array(rank,np.int16); need=np.where((rk==1)|(rk==7),1,2)
assert A.min()==0
rhs={m:need+2*rk-B@np.array(m,np.int16) for m in mus}
reps=sorted(set(tuple(sorted((i,j,7-i-j))) for i in range(8) for j in range(8-i)))
def lift(g,m,i,j):
    k=i+j
    t=3-m[j]-sum(g[i:k])
    free=[a for a in range(i,k) if g[a]==2]
    if t<0 or (t and not free):return None
    h=[20 if v==2 and not i<=a<k else v for a,v in enumerate(g)]
    if free:
        assert len(free)==1
        h[free[0]]+=t
    if np.any(A@np.array(h,np.int16)<rhs[m]):return None
    return tuple(h)

for g,m in surv:
    for i in range(8):
        for j in range(8-i):
            h=lift(g,m,i,j)
            if h is not None:
                print("SURVIVOR",part(h),m,tuple(x+2 for x in part(h)),(i,j),flush=True)
# Dual rank-seven Weyl facets are covered since (g,m) -> (reverse(g),
# 4-reverse(m)) preserves this all-2 slice, wall costs and deficit range.

# Compute the actual seven class counts at a qualifying example in each
# represented orbit. The class slacks are the telescoping C,B,N slacks.
def classified(h,m,i,j):
    x=part(h); out=[0]*7; rows=[]; k=i+j
    def rec(u,p):
        r=len(rows)
        if r==8:
            N=[[w.count(l) for l in range(8)] for w in rows]
            ds=[x[i+s-1]+sum(N[i+s-1][:s-1])-x[i+s]-sum(N[i+s][:s])
                for s in range(1,j+1)]
            ds += [sum(N[a][l] for a in range(k))-sum(N[a][l+1] for a in range(k+1))
                   for l in range(j,k)]
            ds += [N[a][j] for a in range(k+1,8)]
            assert len(ds)==7 and min(ds)==0 and sum(ds)==1
            out[ds.index(1)]+=1;return
        for v,q in options(u,p,min(2,h[r-1]) if r else 2):
            if any(a>b for a,b in zip(v,m)):continue
            rows.append(q);rec(v,q);rows.pop()
    rec((0,)*8,None)
    assert sum(out)==counts(tuple(min(2,v) for v in h))[m]
    return out

# A uniform row shift makes j=0 have Weyl slack 2; try all permutations
# of the symmetric indices instead of assuming the first ordering works.
examples={}
for s in sorted(it.product(range(2),repeat=7),key=lambda s:(sum(s),s)):
    G=cost(s)
    if G>9:continue
    for m in mus:
        if 2*G+cost(gaps(m))>13:continue
        d=list(it.accumulate(x-2 for x in m))[:-1]
        if max(d)<4 or len(set(d))==1:continue
        for i in range(8):
            for j in range(1,8-i):
                orb=tuple(sorted((i,j,7-i-j)))
                if orb in examples:continue
                h=lift(s,m,i,j)
                if h is None:continue
                examples[orb]=(i,j,part(h),m,classified(h,m,i,j))
for orb in reps: print("orbit",orb,"unit projection example",examples.get(orb))
```
