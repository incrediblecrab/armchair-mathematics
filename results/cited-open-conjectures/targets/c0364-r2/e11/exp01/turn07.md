```python
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement
from random import Random

# Split on every prefix Horn facet, not just the first corner.
# The unique positive puzzle slack is the number of copies of letter a
# in row b, where 1 <= a <= r < b <= 8. All indices in code are zero-based.
n = 8
V = [(i,j) for i in range(9) for j in range(i,9)]
def vector(terms):
    v = Counter()
    for x,c in terms:
        v[x] += c
    return tuple(v[x] for x in V)

for r in range(1,8):
    slacks = [vector([((a+1,b+1),1),((a,b),1),
                      ((a+1,b),-1),((a,b+1),-1)])
              for a in range(r) for b in range(r,8)]
    physical = vector([((0,r),1),((r,8),1),((0,8),-1),((r,r),-1)])
    assert tuple(map(sum,zip(*slacks))) == physical

@cache
def lr(lam,mu,nu,cap):
    if (sum(lam)+sum(mu)!=sum(nu) or
        any(x>y for x,y in zip(lam,nu)) or min(lam+mu+nu)<0):
        return 0
    @cache
    def rows(i,used,above):
        if i==len(nu):
            return int(used==mu)
        l,u = lam[i],nu[i]
        cur = [0]*(u-l)
        cnt = list(used)
        def fill(t,right):
            if t<l:
                return rows(i+1,tuple(cnt),tuple(cur))
            bot = above[t-lam[i-1]]+1 if i and t>=lam[i-1] else 0
            ans = 0
            for x in range(bot,min(right,i,len(mu)-1)+1):
                if cnt[x]>=mu[x] or (x and cnt[x]>=cnt[x-1]):
                    continue
                cnt[x]+=1
                cur[t-l]=x
                ans+=fill(t-1,x)
                cnt[x]-=1
                if ans>=cap:
                    return cap
            return ans
        return fill(u-1,i)
    ans = rows(0,(0,)*len(mu),())
    rows.cache_clear()
    return ans

def horns(n):
    out = set()
    for s in range(1,n):
        shape,by = {},{}
        for idx in combinations(range(n),s):
            m = sum(1<<j for j in idx)
            p = tuple(reversed([x-i for i,x in enumerate(idx)]))
            shape[m] = p
            by.setdefault(sum(p),[]).append(m)
        for I,p in shape.items():
            for J,q in shape.items():
                for K in by.get(sum(p)+sum(q),()):
                    v = shape[K]
                    if all(max(a,b)<=c for a,b,c in zip(p,q,v)) and lr(p,q,v,2)==1:
                        out.add((I,J,K))
    return out

H = {s:horns(s) for s in range(1,9)}
assert len(H[8])==8499
for r in range(1,8):
    assert H[r]<=H[8]
    lift = lambda m: (m<<r)|((1<<r)-1)
    assert all(tuple(map(lift,h)) in H[8] for h in H[8-r])
print("Prefix ranks 1..7: verified rectangular puzzle identities and both Horn lifts;",
      "numbers of upper/lower proper lifted tests",
      [(len(H[r]),len(H[8-r])) for r in range(1,8)],flush=True)

# Exact projection for a gap-separated defect:
#   mu[a]>mu[a+1], lambda[b-1]>lambda[b].
# Removing the single low letter in the lower block leaves the independent
# upper and lower tableaux with the following boundaries. Conversely glue
# ANY pair. The extra letter is leftmost with no skew cell above it; every
# other letter below the cut is larger than every letter above. Before the
# defect, the upper content mu[:r]-e_a is dominant. If a=r-1, the cross-cut
# lattice check holds since mu[r-1]-1>=mu[r]; otherwise it holds directly.
def shifted(t,i,d):
    return t[:i]+(t[i]+d,)+t[i+1:]
def projected(lam,mu,nu,r,a,b):
    top = lr(lam[:r],shifted(mu[:r],a,-1),nu[:r],4)
    bot = lr(shifted(lam[r:],b-r,1),mu[r:],nu[r:],4)
    return min(4,top*bot)

# Positivity on the ENTIRE Horn-strict integral margin-one domain:
# upper proper margins are original margins minus 1_{a in J} >= 0.
# Lower lifted original margins equal 1 + unmodified lower margins.
# The corrected lower margins thus equal lifted margin - 1 + 1_{b in I}
# and are nonnegative. Both traces are exact and the gap tests preserve
# dominance. By saturation both projected factors have an integer hive.
# Hence distinct gap-separated (a,b) each contribute an integer hive.

rev = [int(f"{m:07b}"[::-1],2) for m in range(128)]
def defect(m):
    p = [(m>>i).bit_count() for i in range(8)]
    return sum(k*(k-1)//2 for k in Counter(p).values())
D = list(map(defect,range(128)))
classes = [t for t in combinations_with_replacement(range(128),3)
           if t<=tuple(sorted(rev[m] for m in t)) and sum(D[m] for m in t)<=11]
classes.remove((5,127,127))
classes.insert(0,(5,127,127))
assert len(classes)==34304

# Physical forms in the original centered invariant triple: first r on the
# two input legs and last r on the output leg. Simultaneous duality at
# 8-r gives precisely the same form (not another incidence). Check on
# an integral spanning set of each centered weight space.
centered = [tuple(int(i==j)-int(i==7) for i in range(8)) for j in range(7)]
for r in range(1,8):
    for w in centered:
        dual = tuple(-x for x in reversed(w))
        assert sum(w[:r])==sum(dual[:8-r])
        assert sum(w[8-r:])==sum(dual[r:])

def bound(x,y,r):
    head = (1<<r)-1
    tail = 127^((1<<(r-1))-1)
    return max((x&head).bit_count()*(y&tail).bit_count(),
               (y&head).bit_count()*(x&tail).bit_count())

inc,byclass,unmatched = Counter(),Counter(),[]
for t in classes:
    good = 0
    for r in range(1,8):
        line = []
        for o in range(3):
            x,y = [t[j] for j in range(3) if j!=o]
            b = bound(x,y,r)
            assert b==bound(rev[x],rev[y],8-r)
            line.append(b)
            inc[r,b]+=1
            good+=int(b>=4)
        if t==classes[0]:
            unmatched.append((r,*line))
    byclass[good]+=1
wins = [sum(v for (s,b),v in inc.items() if s==r and b>=4) for r in range(1,8)]
assert wins[0]+wins[6]==146266
print("Unmatched orbit first (r, lower bounds for output legs 0,1,2):",unmatched)
print("All classes: exact empty (=3) projections by physical prefix rank:",wins,
      "out of",3*len(classes),"each.")
print("New labeled incidences, omitting previously counted ranks 1 and 7:",
      sum(wins[1:6]),"; all ranks:",sum(wins),"of",21*len(classes))
print("Classes by number of certified physical incidences:",sorted(byclass.items()),flush=True)

# Audit k=1,2,3,4 in individual defect slices directly on the unsplit skew
# diagram. The direct computation imposes no smaller-rank Horn assumptions.
def direct(lam,mu,nu,r,a,b):
    @cache
    def rows(i,used,prev):
        if i==8:
            return int(used==mu)
        l,u = lam[i],nu[i]
        cur = [0]*(u-l)
        cnt = list(used)
        def fill(t,hi):
            if t<l:
                if i==b and not cur:
                    return 0
                return rows(i+1,tuple(cnt),tuple(cur))
            lo = prev[t-lam[i-1]]+1 if i and t>=lam[i-1] else 0
            hi = min(hi,i)
            if i>=r:
                if i==b and t==l:
                    lo,hi = max(lo,a),min(hi,a)
                else:
                    lo = max(lo,r)
            ans = 0
            for x in range(lo,hi+1):
                if cnt[x]>=mu[x] or (x and cnt[x]>=cnt[x-1]):
                    continue
                cur[t-l]=x
                cnt[x]+=1
                ans+=fill(t-1,x)
                cnt[x]-=1
                if ans>=4:
                    return 4
            return ans
        return fill(u-1,i)
    return rows(0,(0,)*8,())

rng = Random(701835)
audit = Counter()
for r in range(1,8):
    done = 0
    while done<5:
        if r==1 and not done:
            lam=(24,21,19,16,11,6,2,0)
            mu=(8,7,7,0,0,0,0,0)
            nu=(31,26,21,18,12,8,3,2)
        else:
            g=[rng.randrange(4) for _ in range(7)]
            lam=tuple(sum(g[i:]) for i in range(8))
            mu=tuple(sorted([rng.randrange(5) for _ in range(8)],reverse=True))
            d=list(mu)
            def transfer(src,dst):
                if d[src]:
                    d[src]-=1
                    d[dst]+=1
                    return True
                return False
            if not transfer(rng.randrange(r),rng.randrange(r,8)):
                continue
            for _ in range(4):
                i,j=(0,r) if rng.randrange(2) else (r,8)
                transfer(rng.randrange(i,j),rng.randrange(i,j))
            nu=tuple(x+y for x,y in zip(lam,d))
            if any(x<y for x,y in zip(nu,nu[1:])):
                continue
        assert sum(lam[:r])+sum(mu[:r])-sum(nu[:r])==1
        tests=[(a,b) for a in range(r) for b in range(r,8)
               if mu[a]>mu[a+1] and lam[b-1]>lam[b]]
        if not tests:
            continue
        for a,b in tests:
            c=projected(lam,mu,nu,r,a,b)
            actual=direct(lam,mu,nu,r,a,b)
            assert actual==c,(lam,mu,nu,r,a,b,actual,c)
            audit[r,c]+=1
        done+=1
print("35 independent boundary audits, five per rank; exact defect thresholds",
      [(r,[audit[r,c] for c in range(5)]) for r in range(1,8)],
      "(columns: 0,1,2,3,>=4). No exclusion claimed for an untested defect pattern.")
```
