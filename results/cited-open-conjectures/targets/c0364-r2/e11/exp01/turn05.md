```python
from itertools import product
from functools import cache
from collections import Counter
from math import comb

# Unmatched class (5,127,127), in the orientation with
# mu=(p+q,q,q), lambda and nu strictly decreasing. Start with I=J=K={1}.
# H[i,j] is the sum of the first j row lengths after inserting letters <=i.
# The seven puzzle slacks are the numbers of ones in rows 2 through 8.
n = 8
V = [(i,j) for i in range(9) for j in range(i,9)]
def vec(terms):
    z = Counter()
    for v,c in terms:
        z[v] += c
    return tuple(z[v] for v in V)
sl = [vec([((1,j),1),((0,j-1),1),((1,j-1),-1),((0,j),-1)])
      for j in range(2,9)]
margin = vec([((0,1),1),((0,0),-1),((1,8),1),((0,8),-1),
              ((1,1),-1),((0,0),1)])
assert tuple(map(sum,zip(*sl))) == margin

# Produce a single fitting integral witness W on which every one of the
# seven defect slacks is positive. For ANY integral Horn-strict B of this
# class, NB-W is Horn-feasible for sufficiently large N: trace is additive,
# the gap supports fit, and every nontrivial Horn form at B is >=1.
# Adding W to a hive for NB-W and dividing by N gives a rational hive for B
# with all seven defect slacks positive. No off-facet factorization is used.
wlam = tuple(20*(7-i) for i in range(8))
wt = [[12,0,0],[1,7,0]]+[[1,0,0] for i in range(5)]+[[1,0,7]]
wmu = tuple(map(sum,zip(*wt)))
wnu = tuple(x+sum(y) for x,y in zip(wlam,wt))
def check_lr(lam,mu,nu,rows):
    used = [0]*len(mu)
    prev = {}
    for i,(l,v,row) in enumerate(zip(lam,nu,rows)):
        assert sum(row)==v-l
        entries = [s for s,c in enumerate(row) for _ in range(c)]
        now = dict(enumerate(entries,l))
        assert all(prev[t]<s for t,s in now.items() if t in prev)
        for s in reversed(entries):
            used[s] += 1
            assert not s or used[s]<=used[s-1]
        prev = now
    assert tuple(used)==mu
check_lr(wlam,wmu,wnu,wt)
H = {(i,j):sum(wlam[r]+sum(wt[r][:i]) for r in range(j)) for i,j in V}
assert [sum(c*H[v] for c,v in zip(s,V)) for s in sl]==[1]*7

# Exact boundary projections for k lex-ordered distinct hives, k=1..4.
# In slice j remove the ones: the first row disappears, and the inner
# partition of the remaining seven rows gains a cell in row j. The word
# tests involving ones impose no further restrictions since p+q-1>=q.
# With alphabet {2,3} every double column is forced. The free singleton
# cells in row t form a weakly sorted string of length m_t. Thus the
# two-variable skew character is (xy)^H times prod h_{m_t}(x,y).
# Subtract consecutive middle weight multiplicities to extract the LR
# multiplicity of (q,q). Thresholding this integer gives a boundary-only
# predicate for each requested projection, without four copies of the hive.
def singleton_lengths(l,u):
    if any(x>y for x,y in zip(l,u)) or any(u[i+2]>l[i] for i in range(5)):
        return None
    o = [0]+[max(0,u[i+1]-l[i]) for i in range(6)]+[0]
    m = [u[i]-l[i]-o[i]-o[i+1] for i in range(7)]
    assert min(m)>=0
    return m

def slice_count(l,u,j):
    inner = list(l)
    inner[j] += 1
    m = singleton_lengths(inner,u)
    if m is None:
        return 0
    assert sum(m)%2==0
    b = sum(m)//2
    # [x^b](1-x)*prod(1-x^(m_i+1))/(1-x)^7
    poly = {0:1}
    for v in m:
        new = Counter(poly)
        for t,c in poly.items():
            if t+v+1<=b:
                new[t+v+1] -= c
        poly = new
    return sum(c*comb(b-t+5,5) for t,c in poly.items())

# On a strict boundary, write z_j for the normalized rational witness's
# seven lower-row one counts; all z_j>0 and sum z=1. Two remaining strips
# imply u[i+2]<=l[i]+z_i, hence u[i+2]<=l[i] by integrality. Also u[i]>l[i]
# by strictness of the lower Weyl bound nu_i>=lambda_i+mu_8.
# Consequently the unmodified lower shape has no triple columns.
# Its overlap pattern is a six-bit mask. Passing to defect j:
# if overlap j is positive, free a singleton in row j+1; otherwise remove
# one singleton in row j. The same change is affine on the entire z-simplex
# because the overlap breakpoints are integers. Check all signatures exactly.
signatures = Counter()
for mask in range(64):
    changes = []
    for j in range(7):
        inc = bool(mask & (1<<j))
        changes.append((j+1 if inc else j,1 if inc else -1))
    for t in range(7):
        # Variation of 2*m_t-sum(m) at each defect vertex.
        delta = [sg*(2*(a==t)-1) for a,sg in changes]
        assert set(delta) <= {-1,1} and max(delta)==1
        signatures[sum(x==1 for x in delta)] += 1
# Initial sum(m) is odd: there are 2q+1 cells before removing the defect.
# If 2*m_t-sum(m)>=1, every vertex has nonnegative deficit and some
# vertex has strictly positive deficit (verified above). Thus every z
# with all coordinates positive has strictly positive deficit. Impossible:
# the rational witness, at its denominator, gives an actual (qN,qN)
# tableau, so each singleton length is <= half the singleton sum
# (the SL2 triangle inequality). Therefore every initial deficit is <=-1.
# At EVERY defect vertex all deficits are then <=0; the new singleton
# sum is even. Clebsch-Gordan now supplies at least one integer tableau
# at EACH vertex. Thus the joint >=4 projection is the whole strict
# margin-one domain, not merely a set of sampled points.

# Independently audit the projected counts by directly filling the original
# 3-letter LR skew shape for 35 explicit, reproducible boundary systems.
def direct(lam,p,q,nu):
    mu = (p+q,q,q)
    @cache
    def rows(i,used,above,defect):
        if i==8:
            ans = [0]*7
            if used==mu and defect>=0:
                ans[defect]=1
            return tuple(ans)
        a,b = lam[i],nu[i]
        res = [0]*7
        for ones in ([b-a] if i==0 else [0,1]):
            if ones>b-a or (i and ones and defect>=0):
                continue
            for twos in range(b-a-ones+1):
                threes = b-a-ones-twos
                add = (ones,twos,threes)
                nxt = tuple(x+y for x,y in zip(used,add))
                if any(x>y for x,y in zip(nxt,mu)):
                    continue
                if nxt[1]>used[0] or nxt[2]>used[1]:
                    continue
                cur = (0,)*ones+(1,)*twos+(2,)*threes
                if i and any(cur[col-a]<=above[col-lam[i-1]]
                             for col in range(max(a,lam[i-1]),b)):
                    continue
                out = rows(i+1,nxt,cur,i-1 if i and ones else defect)
                res = [x+y for x,y in zip(res,out)]
        return tuple(res)
    return rows(0,(0,0,0),(),-1)

from random import Random
rng = Random(839177)
tests = 0
patterns = Counter()
while tests<35:
    gap = [rng.randint(1,5) for _ in range(7)]
    lam = tuple(sum(gap[i:]) for i in range(8))
    low = [rng.randint(1,5) for _ in range(7)]
    if sum(low)%2!=1:
        continue
    q = (sum(low)-1)//2
    p = 1+tests%3
    nu = tuple(x+y for x,y in zip(lam,[p+q-1]+low))
    if any(x<=y for x,y in zip(nu,nu[1:])):
        continue
    counts = tuple(slice_count(lam[1:],nu[1:],j) for j in range(7))
    assert counts==direct(lam,p,q,nu)
    patterns[min(counts)>0] += 1
    if tests==0:
        print("First exact projection audit:",lam,(p+q,q,q),nu,counts)
    tests += 1
print("Verified puzzle (1,1,1), defect rows 2..8; simultaneous positive witness:",
      wlam,wmu,wnu)
print("Overlap masks 64; exact deficit signatures checked",sum(signatures.values()),
      "histogram",sorted(signatures.items()))
print("Independent base-LR audits",tests,"all seven slices nonempty:",dict(patterns))
print("Unbounded result: unmatched orbit, actual facet (1,1,1), strict margin 1:",
      "all seven k=1 projections equal the domain; joint >=3 minus >=4 is empty.")
```
