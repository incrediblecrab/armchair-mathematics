```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import hashlib, random, time
import numpy as np

# Paired-column reduction on the entire two-end tie, not selected gap
# sizes. Normalize lambda_8=mu_8=0. Try either input order so that
# lambda_7>0 and mu_1>mu_2. The bottom cell is then detached, and
# the first-row ballot constraint cannot obstruct a delayed 1.
start=time.monotonic()

@lru_cache(maxsize=60000)
def lr(L,M,N,limit=0):
    if (sum(L)+sum(M)!=sum(N) or any(x>y for x,y in zip(L,N))
        or any(min(p)<0 or any(a<b for a,b in zip(p,p[1:])) for p in (L,M,N))):
        return 0
    n=len(N)
    @lru_cache(None)
    def visit(i,used,prev):
        if i==n: return 1
        w=N[i]-L[i]
        cap=[min(M[k]-used[k],used[k-1]-used[k] if k else w) for k in range(i+1)]
        tail=[0]*(i+2)
        for k in reversed(range(i+1)): tail[k]=tail[k+1]+cap[k]
        acc=[]; ans=0
        def row(k,left):
            nonlocal ans
            if k>i:
                if not left:
                    nxt=tuple(used[j]+(acc[j] if j<=i else 0) for j in range(n))
                    cum=[]; s=0
                    for a in acc: s+=a; cum.append(s)
                    ans+=visit(i+1,nxt,tuple(cum))
                return
            hi=min(cap[k],left)
            if i:
                hi=min(hi,L[i-1]-L[i]+(prev[k-1] if k else 0)-(w-left))
            for z in range(max(0,left-tail[k+1]),hi+1):
                acc.append(z); row(k+1,left-z); acc.pop()
                if limit and ans>=limit: break
        if w<=tail[0]: row(0,w)
        return min(ans,limit) if limit else ans
    return visit(0,(0,)*n,())

def hornmat(n):
    rows=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        sh={s:tuple(v-i for i,v in reversed(list(enumerate(s)))) for s in S}
        idx={s:tuple(int(j in s) for j in range(n)) for s in S}
        by={}
        for s in S: by.setdefault(sum(sh[s]),[]).append(s)
        for a,b in product(S,repeat=2):
            for c in by.get(sum(sh[a])+sum(sh[b]),()):
                if lr(sh[a],sh[b],sh[c],2)==1:
                    rows.append(idx[a]+idx[b]+tuple(-i for i in idx[c]))
    return np.array(rows,dtype=np.int32)
H6=hornmat(6); H8=hornmat(8)
assert len(H8)==8499
# Include row 1 in all three index sets, shift the six middle indices
# by 1, and omit row 8. The new Horn slack is 1 + the old one.
# Thus every Horn-strict eight-row boundary in this slice has feasible
# six-row center, even when some of its center Horn slacks are zero.
h8set=set(map(tuple,H8.tolist()))
for h in H6.reshape(-1,3,6):
    assert (1,*h[0],0,1,*h[1],0,-1,*h[2],0) in h8set

def mask(p): return tuple(int(a>b) for a,b in zip(p,p[1:]))
def cost(g):
    run=c=0
    for v in g:
        run=0 if v else run+1; c+=run
    return c

# Write alpha,beta,gamma for rows 2..7. Relative to the center
# coefficient c, the bottom-1 class contributes exactly c. The other
# classes have inner alpha+e_p and content beta-e_k. Here p indexes
# the delayed 1, k the bottom letter (in the six-letter alphabet).
#
# If all k are allowed, for each allowed p the k-sum is >=c:
# V_(alpha+e_p) tensor V* contains V_alpha, and V_beta tensor V*
# is the multiplicity-free sum of V_(beta-e_k). Dually each k-column
# sums to >=c if all p are allowed. With neither omission, the double
# sum is the multiplicity at gamma in alpha tensor beta tensor End(V).
# It is also >=c times the number of distinct parts of gamma, since
# V_gamma tensor End(V) contains that many copies of V_gamma.
def branches(A,B,C):
    if not (A[-1] and B[0]): return 0
    da,db,dc=(1+sum(v[1:6]) for v in (A,B,C))
    if A[0] and B[-1]: return 1+max(da,db,dc)
    if B[-1]: return 1+(da-1)
    if A[0]: return 1+(db-1)
    return 1
masks=list(product((0,1),repeat=7))
costs={g:cost(g) for g in masks}
bins=Counter(); cat=Counter(); examples={}
for a in masks:
    if costs[a]>9: continue
    for b in masks:
        budget=min(9,13-costs[a]-costs[b])
        if budget<0: continue
        for c in masks:
            if costs[c]>budget: continue
            k=max(branches(a,b,c),branches(b,a,c))
            bins[k]+=1
            if k>=4:
                tag=(a[0]+b[0],a[-1]+b[-1])
                cat[tag]+=1; examples.setdefault(tag,(a,b,c,k))
print("ordered support masks BEFORE Horn feasibility, by certified multiplier",
      sorted(bins.items()),"certified >=4 by (#leading,#trailing positive input gaps)",
      sorted(cat.items()),flush=True)
# This is a lower bound at every point of each certified mask, not a
# claim that all masks occur. No center unit tie or other Horn tie was
# discarded. A simultaneous all-positive mask with multiplier <4
# would require three six-row partitions each having <=2 distinct
# parts, costing at least 3*6>13.
assert all(max(branches(a,b,c),branches(b,a,c))>=4
           for a,b,c in product([g for g in masks if g[0] and g[-1]],
                                [g for g in masks if g[0] and g[-1]],masks)
           if max(costs[a],costs[b],costs[c])<=9 and costs[a]+costs[b]+costs[c]<=13)

def lift(A,B,C,u,v,a,b):
    # A,B have last part zero; C retains its last part. The four outer
    # rays are the paired columns of heights 1 and 7 on the two inputs.
    al=tuple(z+a for z in A); be=tuple(z+b for z in B); ga=tuple(z+a+b for z in C)
    return ((al[0]+u,)+al+(0,), (be[0]+v,)+be+(0,),
            (al[0]+be[0]+u+v-1,)+ga+(1,))
def inc(p,i,h):
    return p[:i]+(p[i]+h,)+p[i+1:]
def parents(T):
    L,M,N=T; al,be,ga=L[1:-1],M[1:-1],N[1:-1]
    root=lr(al,be,ga)
    vals={}
    for i,k in product(range(6),repeat=2):
        if not i and L[0]==L[1]: continue
        v=lr(inc(al,i,1),inc(be,k,-1),ga)
        if v: vals[i+2,k+2]=v
    return root,vals

# Construct a direct LR-rule audit, not a check against another
# implementation of the branching formula. Positive endpoint gaps
# can all be lowered to 1 for counting, zero gaps stay zero. A seed
# need not itself satisfy the residual width cutoff. Independently
# increase each positive gap and check equality of the exact count.
@lru_cache(None)
def parts(area,top,n):
    if not n: return ((),) if not area else ()
    return tuple((i,)+u for i in range((area+n-1)//n,min(area,top)+1)
                 for u in parts(area-i,i,n-1))
rng=random.Random(310721)
centers=[p+(0,) for area in range(21) for p in parts(area,4,5)]
audit=hashlib.sha256(); stats=Counter(); best={}; checks=0
for attempt in range(40000):
    if time.monotonic()-start>215 or min((stats[u,b] for u,b in product(range(2),repeat=2)))>=40: break
    A,B=rng.choice(centers),rng.choice(centers)
    pool=parts(sum(A)+sum(B),A[0]+B[0],6)
    if not pool: continue
    C=rng.choice(pool)
    if np.min(H6@np.array(A+B+C,dtype=np.int32))<0: continue
    for u,b in product(range(2),repeat=2):
        if stats[u,b]>=40: continue
        small=lift(A,B,C,u,1,1,b)
        big=lift(A,B,C,3*u,4,4,3*b)
        L,M,N=big; g=tuple(map(mask,big))
        if max(map(cost,g))>9 or sum(map(cost,g))>13 or min(L[0],M[0])<5: continue
        d=np.cumsum(np.array(L)+M-N)
        if min(d[1:6])<2 or max(d)<4: continue
        sl=H8@np.array(L+M+N,dtype=np.int32)
        if sl.min()<1: continue
        root,ch=parents(small); predicted=root+sum(ch.values())
        assert root>0 and predicted>=root*max(branches(*g),branches(g[1],g[0],g[2]))
        assert predicted==lr(*small)==lr(*big),(small,big,predicted,lr(*small),lr(*big))
        for gap in range(4):
            t=[u,1,1,b]
            if not t[gap]: continue
            t[gap]+=1
            assert lr(*lift(A,B,C,*t))==predicted
            checks+=1
        audit.update(repr((A,B,C,u,b,small,big,root,sorted(ch.items()),predicted)).encode()+b"\n")
        stats[u,b]+=1
        ex=(predicted,big,root,sorted(ch.items()),tuple(map(int,d[:-1])),int((sl==1).sum()))
        if (u,b) not in best or ex<best[u,b]: best[u,b]=ex
print("exact boundary audits by (first lambda gap positive,last mu gap positive)",
      sorted(stats.items()),"individual paired-column invariance checks",checks,
      "SHA256",audit.hexdigest(),flush=True)
for k,ex in sorted(best.items()):
    print("minimum sampled",k,"count,boundary,bottom-1 count,other class counts,deficits,unit ties",
          ex,flush=True)
print("seconds",round(time.monotonic()-start,2),flush=True)
```
