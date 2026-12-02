```python
from collections import Counter
from functools import cache
from itertools import product, combinations
from math import gcd, prod
from time import monotonic

# Test arbitrary thin sets in all four planes of the pencil through a
# ternary full line, including sets not contained in any affine chart.
start = monotonic()
K = 12

def mask(it):
    return sum(1 << i for i in it)

@cache
def pts(d):
    return [v for v in product(range(3), repeat=d)
            if next((a for a in v if a), 0) == 1]

def submasks(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

subs, hyps = [], []
for d in range(5):
    ix = {v:i for i,v in enumerate(pts(d))}
    sub = []
    for e in range(d):
        for piv in combinations(range(d), e):
            slots = [(i,j) for i,a in enumerate(piv) for j in range(a+1,d) if j not in piv]
            for vals in product(range(3), repeat=len(slots)):
                rows = [[int(a==j) for j in range(d)] for a in piv]
                for (i,j),v in zip(slots,vals):
                    rows[i][j] = v
                loc = {0:0}
                y = 0
                for b,w in enumerate(pts(e)):
                    v = tuple(sum(w[i]*rows[i][j] for i in range(e))%3 for j in range(d))
                    a = next(x for x in v if x)
                    i = ix[tuple(a*x%3 for x in v)]
                    y |= 1<<i
                    loc.update({x|(1<<i):z|(1<<b) for x,z in loc.items()})
                sub.append((e,y,loc))
    subs.append(sub)
    hyps.append([y for e,y,_ in sub if e==d-1])

F = mask(i for i,v in enumerate(pts(4)) if v[:2]==(0,0))
v = 1 << pts(4).index((1,0,0,0))
w = 1 << pts(4).index((0,1,0,0))
PA = mask(i for i,x in enumerate(pts(4)) if x[1]==0)
PB = mask(i for i,x in enumerate(pts(4)) if x[3]==0)
assert F&PA==F and (F&PB).bit_count()==1
lines = [y for e,y,_ in subs[4] if e==2 and y&v]
la = [y for y in lines if not y&~PA]
lb = [y for y in lines if not y&~PB and not y&F]
assert len(la)==4 and len(lb)==3
meet = PA&PB

bound = prod((3**i-1)//2 for i in range(1, K+5))
bits = bound.bit_length()+1
B = 1<<bits
D = [1,1]
for n in range(2,K+5):
    D.append(D[-1]-B*D[-2])

@cache
def gaussian(n,j):
    if not 0<=j<=n: return 0
    if not j: return 1
    return gaussian(n-1,j-1)+3**j*gaussian(n-1,j)

@cache
def weights(d,e,h):
    ret = []
    for k in range(K+1):
        row = []
        for j in range(k-h+1):
            c = d+k-e-j
            if c<=0: continue
            m = (-1 if c%2==0 else 1)*gaussian(k,j)*prod(3**(k-j)-3**a for a in range(h))
            row.append((j, m*D[c], m*D[c-1]))
        ret.append(row)
    return ret

def lin(terms):
    out = [0]*(2*K+2)
    for a,m in terms:
        for i,x in enumerate(a):
            out[i] += m*x
    return out

@cache
def span(d,s):
    return all(s&~y for y in hyps[d])

class Record:
    def __init__(self,d,f,sub,kid,selfs):
        self.d = d
        self.kids = [(u,h,m) for (u,h),m in kid.items()]
        rhs = lin([(u.whole(d),m) for u,m in sub.items()] +
                  [(u.part(d,h),m) for u,h,m in self.kids])
        self.kids.extend((self,h,m) for h,m in selfs.items())
        A,H = rhs[:K+1],rhs[K+1:]
        if not d: A[0]=H[0]=1
        for k in range(1,K+1):
            if not f:
                A[k]=H[k]=0
                continue
            for h,m in selfs.items():
                for j,wa,wh in weights(d,d,h)[k]:
                    b=A[j]*m
                    A[k]+=b*wa; H[k]+=b*wh
        self.A,self.H=A,H

    @cache
    def part(self,d,h):
        return tuple(sum(self.A[z[0]]*z[l] for z in row)
                     for l in (1,2) for row in weights(d,self.d,h))

    @cache
    def whole(self,d):
        return lin([(u.part(d,h),m) for u,h,m in self.kids])

@cache
def rec(d,f,t):
    # For nonspanning top colors only, retain the formal h=0 self term.
    # This extends H to V(T); every other term depends on a proper slice.
    assert span(d,f|t) or d==4
    sub,kid,selfs = Counter(),Counter(),Counter({0:1})
    for e,y,loc in subs[d]:
        fy,ty = f&y,t&y
        if span(e,loc[fy]|loc[ty]):
            sub[rec(e,loc[fy],loc[ty])] += 1
        if span(d,f|ty):
            if ty==t: selfs[d-e] += 1
            else: kid[rec(d,f,ty),d-e] += 1
    return Record(d,f,sub,kid,selfs)

# Signed packing decode also works for the artificial nonspanning values.
def unpack(z,r):
    a=[]
    for _ in range((r-1)//2+1):
        x=(z+B//2)%B-B//2
        a.append(x)
        z=(z-x)//B
    assert z==0
    return tuple(a)

seps = [
    [(1,2)], [(1,4),(1,1)], [(1,4),(1,1)],
    [(1,4),(1,1),(2,1)], [(1,8),(1,2),(1,1)],
    [(1,8),(1,2),(1,1),(3,1)], [(1,8),(1,2),(1,1),(2,1)],
    [(1,8),(1,4),(1,1),(2,1),(4,1)], [(1,8),(1,4),(1,2),(1,1),(3,1)],
    [(1,16),(1,4),(1,2),(1,1),(2,1),(6,1)],
    [(1,16),(1,4),(1,2),(1,1),(2,1),(4,1)]
]
tests = [(r,tuple((-1)**i*(-a)**j*b**((r-1)//2-j) for j in range((r-1)//2+1)))
         for r,row in enumerate(seps,6) for i,(a,b) in enumerate(row,1)]
# An additional signed test directly implying B_1^2 > 5 A C at rank 6.
tests.append((6,(-5,2,-1)))

@cache
def scores(t):
    u=rec(4,F,t)
    polys={r:unpack(u.H[r-4],r) for r in range(6,17)}
    return tuple(sum(a*b for a,b in zip(polys[r],weight)) for r,weight in tests)

@cache
def delta(t):
    assert not t&v
    return tuple(y-x for x,y in zip(scores(t),scores(t|v)))

# Mobius reconstruction on the proper subspaces of Q:
# V(T)=sum_plane V(T&plane)-3 sum_line V(T&line)
#       +27 sum_point V(T&point)-729 V(empty).
# Verify also for thin spanning sets that meet all four pencil planes.
for t in [v|w, mask(i for i,x in enumerate(pts(4)) if x[2:]==(0,0)),
          ((1<<40)-1)^F]:
    direct=rec(4,F,t).H
    for k in (2,3,12):
        rhs=sum({3:1,2:-3,1:27,0:-729}[e]*rec(4,F,t&y).H[k] for e,y,_ in subs[4])
        assert rhs==direct[k]

# Of the 13 planes through v one contains F (A); the other twelve
# are of type B. Each B shares one meeting line with A and has
# three lines skew to F. Skew lines occur in four B-planes each.
N=len(tests)
bmin=[[None]*N for _ in range(3)]
for t in submasks(PB&~(v|F)):
    dt=delta(t)
    ds=[delta(t&l) for l in lb]
    j=(t&meet).bit_count()
    row=bmin[j]
    for i in range(N):
        val=4*dt[i]-3*sum(s[i] for s in ds)
        if row[i] is None or val<row[i]: row[i]=val

minimum=[None]*N
for t in submasks(PA&~(v|F)):
    dt=delta(t)
    js=[(t&l).bit_count() for l in la]
    ds=[delta(t&l) for l in la]
    for i in range(N):
        val=(108*delta(0)[i]+4*dt[i]-12*sum(s[i] for s in ds)
             +3*sum(bmin[j][i] for j in js))
        if minimum[i] is None or val<minimum[i]: minimum[i]=val

# Every spanning T contains an equivalent two-point seed. At most 34
# further points are inserted. Nonpositive lower bounds are NOT failures.
seed=scores(v|w)
for r in range(6,17):
    I=[i for i,(s,_) in enumerate(tests[:-1]) if s==r]
    print("rank",r,"4*seed sign values",[4*seed[i] for i in I],
          "certified lower bounds for 4*single-point sign increments",[minimum[i] for i in I],
          "all-T certificate?",all(4*seed[i]+34*min(0,minimum[i])>0 for i in I),flush=True)
print("extra quadratic test -5A+2B1-C; seed, lower bound on 4*increment:",
      seed[-1],minimum[-1],"elapsed",round(monotonic()-start,1),flush=True)
```
