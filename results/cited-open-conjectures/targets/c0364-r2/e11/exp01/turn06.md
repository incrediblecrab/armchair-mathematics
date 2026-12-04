```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from random import Random

# All rank-eight gap classes, starting with (5,127,127). Extend the first
# margin-one projection to arbitrary content, not just three-letter content.
# In the working LR orientation let lambda1+mu1-nu1=1 and mu1>mu2.
# Row 1 consists of mu1-1 ones. The remaining one goes in row j+1,
# where j=1..7 and lambda_j>lambda_{j+1}. Delete the first row and all
# ones, then decrement the letters. The exact fiber in slice j is
# LR(nu[1:] / (lambda[1:]+e_j), mu[1:]); no lattice test was lost,
# since even before the missing one appears we already have >=mu2 ones.
# Consequently the k-th slice projection is exactly the lower coefficient
# >=k. In particular k=1 can be eliminated completely by lifting Horn forms.

@cache
def lr(lam,mu,nu,cap):
    if sum(lam)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(lam,nu)):
        return 0
    m = len(mu)
    @cache
    def rows(i,used,above):
        if i==len(nu):
            return int(used==mu)
        a,b = lam[i],nu[i]
        cur = [0]*(b-a)
        u = list(used)
        def fill(t,hi):
            if t<a:
                return rows(i+1,tuple(u),tuple(cur))
            lo = above[t-lam[i-1]]+1 if i and t>=lam[i-1] else 0
            s = 0
            for k in range(lo,min(hi,i,m-1)+1):
                if u[k]==mu[k] or (k and u[k]==u[k-1]):
                    continue
                u[k]+=1
                cur[t-a]=k
                s+=fill(t-1,k)
                u[k]-=1
                if s>=cap:
                    return cap
            return s
        return fill(b-1,i)
    return rows(0,(0,)*m,())

def horn(n):
    facets = set()
    for r in range(1,n):
        shape = {}
        bysize = {}
        for idx in combinations(range(n),r):
            m = sum(1<<t for t in idx)
            p = tuple(reversed([t-j for j,t in enumerate(idx)]))
            shape[m] = p
            bysize.setdefault(sum(p),[]).append(m)
        for I,a in shape.items():
            for J,b in shape.items():
                for K in bysize.get(sum(a)+sum(b),()):
                    c = shape[K]
                    if any(max(x,y)>z for x,y,z in zip(a,b,c)):
                        continue
                    if lr(a,b,c,2)==1:
                        facets.add((I,J,K))
    return facets

H7,H8 = horn(7),horn(8)
assert len(H8)==8499
lift = lambda m: (m<<1)|1
assert all(tuple(map(lift,h)) in H8 for h in H7)
print("Proper rigid Horn forms in rank 7:",len(H7),
      "; all lift to verified rank-8 facets by adding index 1 on every side.")

# On this margin-one domain each lifted form equals 1 + the original
# lower-rank form BEFORE adding e_j. Strictness of the lifted form makes
# the unmodified lower form >=0; adding e_j only increases it. This proves
# lower-rank Horn feasibility for EVERY addable j. The trace is exact after
# adding e_j. Saturation gives an integer hive, separately in every slice.
# Verify the linear-form identity before and after the unit defect.
for I,J,K in H7:
    for m in (I,J,K):
        assert tuple((lift(m)>>s)&1 for s in range(8)) == (
            (1,)+tuple((m>>s)&1 for s in range(7)))
    assert all(((I>>j)&1) in (0,1) for j in range(7))

# Independently verify the puzzle identity in hive coordinates in the actual
# working orientation. Before applying it to another LR-equivalent orientation,
# identify the physical margin in the original centered invariant weight triple.
V = [(i,j) for i in range(9) for j in range(i,9)]
def delta(*terms):
    z=Counter()
    for v,c in terms:
        z[v]+=c
    return tuple(z[v] for v in V)
sl=[delta(((1,j),1),((0,j-1),1),((1,j-1),-1),((0,j),-1))
    for j in range(2,9)]
f=delta(((0,1),1),((0,0),-1),((1,8),1),((0,8),-1),
        ((1,1),-1),((0,0),1))
assert tuple(map(sum,zip(*sl)))==f
# Centered invariant weights are X=lambda, Y=mu, Z=-reverse(nu),
# after subtracting their respective means. The physical corner is indexed
# by (dual, output leg): sum(first of both sources)+last of the output leg
# in that orientation. Verify symbols, including simultaneous dualization.
def coord(dual,leg,pos):
    return (leg,7-pos if dual else pos,-1 if dual else 1)
for dual in (False,True):
    for o in range(3):
        a,b=[i for i in range(3) if i!=o]
        physical=sorted([coord(dual,a,0),coord(dual,b,0),coord(dual,o,7)])
        for src,content in ((a,b),(b,a)):
            assert sorted([coord(dual,src,0),coord(dual,content,0),
                           coord(dual,o,7)])==physical

reverse=[int(f"{m:07b}"[::-1],2) for m in range(128)]
def defect(m):
    p=[(m>>i).bit_count() for i in range(8)]
    return sum(k*(k-1)//2 for k in Counter(p).values())
D=list(map(defect,range(128)))
classes=[t for t in combinations_with_replacement(range(128),3)
         if t<=tuple(sorted(reverse[m] for m in t)) and sum(D[m] for m in t)<=11]
assert len(classes)==34304 and (5,127,127) in classes
classes.remove((5,127,127))
classes.insert(0,(5,127,127))
inc=Counter()
byclass=Counter()
unmatched=[]
for t in classes:
    bounds=[]
    for dual in (False,True):
        w=[reverse[m] if dual else m for m in t]
        for o in range(3):
            a,b=[k for k in range(3) if k!=o]
            bound=max([0]+[w[x].bit_count() for x,y in ((a,b),(b,a)) if w[y]&1])
            bounds.append(bound)
            inc[bound]+=1
            if t==(5,127,127):
                unmatched.append((dual,o,bound))
    byclass[sum(x>=4 for x in bounds)]+=1
print("Unmatched orbit (dual flag, output leg 0..2, certified lower bound):",unmatched)
print("All 34,304 classes, six labeled corner incidences per representative;",
      "slice lower bounds (0 means not certified):",sorted(inc.items()))
print("Classes by number of corner incidences with empty joint (=3) projection:",
      sorted(byclass.items()))
print("Completed unbounded corner-incidence exclusions:",sum(v for k,v in inc.items() if k>=4),
      "of",6*len(classes),"(labeled incidences, not symmetry orbits).")

# Audit the projection by a different direct LR computation that fixes the
# row of the missing one. Compare all four thresholds, including zero slices.
def direct_slice(lam,mu,nu,j,cap=4):
    @cache
    def rows(r,used,above):
        if r==8:
            return int(used==mu)
        a,b=lam[r],nu[r]
        on=b-a if r==0 else int(r==j+1)
        if on>b-a or used[0]+on>mu[0]:
            return 0
        u=list(used)
        cur=[0]*(b-a)
        def fill(t,hi):
            if t<a+on:
                if r and any(above[col-lam[r-1]]>=0
                             for col in range(max(a,lam[r-1]),a+on)):
                    return 0
                u[0]+=on
                ans=rows(r+1,tuple(u),tuple(cur))
                u[0]-=on
                return ans
            lo=1
            if r and t>=lam[r-1]:
                lo=max(lo,above[t-lam[r-1]]+1)
            ans=0
            for x in range(lo,min(r,hi,7)+1):
                if u[x]==mu[x] or u[x]>=u[x-1]:
                    continue
                u[x]+=1
                cur[t-a]=x
                ans+=fill(t-1,x)
                u[x]-=1
                if ans>=cap:
                    return cap
            return ans
        return fill(b-1,r)
    return rows(0,(0,)*8,())

rng=Random(601735)
audited=0
hist=Counter()
while audited<35:
    gap=[rng.randrange(4) for _ in range(7)]
    lam=tuple(sum(gap[i:]) for i in range(8))
    mu=tuple(sorted([rng.randrange(1,6) for _ in range(rng.randrange(3,7))],reverse=True))
    mu=(mu[0]+1,)+mu[1:]+(0,)*(8-len(mu))
    d=[0]*7
    for _ in range(sum(mu[1:])+1):
        d[rng.randrange(7)]+=1
    nu=tuple(x+y for x,y in zip(lam,[mu[0]-1]+d))
    if any(nu[i]<nu[i+1] for i in range(7)):
        continue
    for j in range(7):
        a=list(lam[1:])
        a[j]+=1
        count=lr(tuple(a),mu[1:],nu[1:],4) if gap[j] else 0
        assert count==direct_slice(lam,mu,nu,j)
        hist[count]+=1
    audited+=1
print("Independent mixed-content audits:",audited,"boundaries, 245 defect slices;",
      "counts truncated at four:",sorted(hist.items()))
```
