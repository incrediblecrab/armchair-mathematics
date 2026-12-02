```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import comb, floor, log2, sqrt
from time import monotonic
import numpy as np

start = monotonic()
N, bits = 30, 192
X = 1 << bits
D = [(-1)**k * ((X**(k+1)-1)//(X-1)) for k in range(N+1)]
V = [(-X)**k for k in range(N+1)]
FB = [1]
for k in range(1, N+1):
    FB.append(-sum(comb(k,h)*FB[h]*D[k-h] for h in range(k)))

# F=D^{-1}, H*=FV. A stage (m,r) adds free elements up to size m,
# then truncates to rank r. Aggregate F(bottom,flat x Boolean_s) by flat rank.
@cache
def row(stages, j, s):
    if not stages:
        return FB[s] if j == 0 else 0
    m,r = stages[-1]
    prev = stages[:-1]
    m0,r0 = prev[-1] if prev else (0,0)
    if j < r:
        return sum(comb(m-m0,h)*row(prev,j-h,s+h)
                   for h in range(max(0,j-r0), min(j,m-m0)+1))
    assert j == r
    if r+s == 0:
        return 1
    return -sum(comb(s,h)*row(stages,i,h)*D[r+s-i-h]
                for i in range(r+1) for h in range(s+1) if (i,h)!=(r,s))

@cache
def nested(n,l,p):
    # Primal nested basis constraints: at most 2 in a fixed l-line,
    # at most 3 in a fixed p-plane containing it. Zero means absent.
    stages = ()
    if p: stages += ((n-p,n-p-1),)
    if l: stages += ((n-l,n-l-2),)
    m0,r0 = stages[-1] if stages else (0,0)
    r = n-4
    H = 0
    for j in range(r):
        total = sum(comb(n-m0,h)*row(stages,j-h,h)
                    for h in range(max(0,j-r0),min(j,n-m0)+1))
        H += total*(V[r-j]-D[r-j])
    coef = [(H >> (bits*i)) % X for i in range(r)]
    assert H >> (bits*r) == 0 and coef == coef[::-1]
    g = []
    for i in range((r-1)//2+1):
        g.append(coef[i]-sum(v*comb(r-1-2*k,i-k) for k,v in enumerate(g)))
    return tuple(g)

def add(a,b,m=1):
    return tuple(x+m*y for x,y in zip(a,b))

@cache
def line(n,l):
    return add(nested(n,l,0),nested(n,0,0),-1)

@cache
def plane(n,p,long):
    U = nested(n,0,0)
    if p == 3 or (len(long)==1 and long[0]==p-1):
        return (0,)*len(U)
    P = nested(n,0,p)
    ans = add(P,U,-1)
    for l in long:
        ans = add(ans, add(add(nested(n,l,p),nested(n,l,0),-1),add(P,U,-1),-1))
    return ans

@cache
def join(n,l,m):
    ans = plane(n,l+m,tuple(sorted(v for v in (l,m) if v>=3)))
    for i,j in ((l,m),(m,l)):
        ans = add(ans,plane(n,i+1,(i,) if i>=3 else ()),-j)
    return ans

# Check the transform against the independently certified split example.
g = add(nested(14,0,0),line(14,3),2)
for p in (8,6): g = add(g,plane(14,p,(3,)))
assert g == (618,454137,14623885,68326484,44631149), g

@cache
def cuts(n):
    if n==14:
        return (Fraction(0),Fraction(-7,1024),Fraction(-11,128),Fraction(-1,2),None)
    g = nested(n,0,0)
    roots = np.roots([float(v)/g[-1] for v in reversed(g)])
    assert all(abs(z.imag)<1e-10 and z.real<0 for z in roots)
    a = sorted(-z.real for z in roots)
    out = [Fraction(0)]
    for x,y in zip(a,a[1:]):
        z = sqrt(x*y)
        step = Fraction(2)**(floor(log2(z))-5)
        out.append(-round(z/float(step))*step)
    return (*out,None)

@cache
def scores(n,g):
    d=len(g)-1
    return tuple(g[-1] if t is None else
                 (-1)**i*sum(v*t.numerator**j*t.denominator**(d-j)
                             for j,v in enumerate(g))
                 for i,t in enumerate(cuts(n)))

def mask(v):
    return sum(1<<i for i in v)

@cache
def side(m,c,mode,shift):
    if mode==0: blocks=[range(m)]
    elif mode==1: blocks=[range(m-1)]
    elif mode==2: blocks=[range((m+1)//2),range((m+1)//2,m)]
    elif mode==3: blocks=[[0,*range(i,min(m,i+2))] for i in range(1,m,2)]
    elif mode==4:
        blocks=[range(i,min(m,i+3)) for i in range(0,m,3)]
        blocks += [range(0,m,3)]
    elif mode==5: blocks=[range(min(4,m)),[0,*range(4,m)]]
    else: blocks=[]
    loose=[mask(v) for v in blocks if len(v)>=2]
    allpairs=list(combinations(range(m),2))
    assert all((u&v).bit_count()<=1 for u,v in combinations(loose,2))
    occupied=set()
    spokes=[[] for _ in range(c)]
    if mode in (2,4,6):
        group=[]
        for i in reversed(range(m)):
            if all(not any(b>>i&1 and b>>j&1 for b in loose) for j in group):
                group.append(i)
        if len(group)>=2:
            spokes[0].append(mask(group))
            occupied.update(combinations(sorted(group),2))
    for i,j in allpairs:
        q=(1<<i)|(1<<j)
        if (i,j) in occupied or any(b&q==q for b in loose): continue
        z=(i+j+shift)%m
        if z<c and not any(b&q for b in spokes[z]):
            spokes[z].append(q)
        else:
            loose.append(q)
    return tuple(loose),tuple(tuple(v) for v in spokes)

def baseline(n,c,A,B):
    g=nested(n,0,0)
    total=Counter([c] if c>=3 else [])
    for m,(loose,spokes) in (A,B):
        longs=[b.bit_count() for b in loose if b.bit_count()>=3]
        longs.extend(b.bit_count()+1 for z in spokes for b in z)
        total.update(longs)
        if c>=3: longs.append(c)
        g=add(g,plane(n,m+c,tuple(sorted(longs))))
    for l,mult in total.items(): g=add(g,line(n,l),mult)
    forced=Counter(tuple(sorted((u.bit_count()+1,v.bit_count()+1)))
                   for za,zb in zip(A[1][1],B[1][1]) for u in za for v in zb)
    for (l,m),mult in forced.items():
        g=add(g,plane(n,l+m-1,(l,m)),mult)
    # All other mixed planes have three points or are a line plus one point.
    return g

def conflict_graph(aa,bb):
    ed=[(i,j) for i in range(len(aa)) for j in range(len(bb))]
    adj=[0]*len(ed)
    for e,(i,j) in enumerate(ed):
        for f in range(e):
            k,h=ed[f]
            if (i==k and bb[j]&bb[h]) or (j==h and aa[i]&aa[k]):
                adj[e] |= 1<<f
                adj[f] |= 1<<e
    return ed,adj

def minimum(w,adj):
    # Negative-cost joins are a maximum-weight independent-set problem.
    @cache
    def solve(s):
        if not s: return (0,0)
        q=s
        best=-1
        while q:
            b=q&-q; q-=b
            j=b.bit_length()-1
            deg=(adj[j]&s).bit_count()
            if deg>best: best,i=deg,j
        if best==0:
            return sum(w[j] for j in range(len(w)) if s>>j&1),s
        b=1<<i
        x=solve(s^b)
        y,t=solve((s^b)&~adj[i])
        return min(x,(w[i]+y,t|b))
    out=solve(sum(1<<j for j,v in enumerate(w) if v<0))
    solve.cache_clear()
    return out

modes=((1,3),(4,2),(3,5),(2,0),(0,4),(5,1),(3,3),(4,4),(6,3))
example=None
lost=None
grand=Counter()
for n in range(14,31):
    stats=Counter()
    for c in range(2,n-5):
        for b in range(3,(n-c)//2+1):
            a=n-b-c
            for shift,(ma,mb) in enumerate(modes):
                A=side(a,c,ma,shift%a)
                B=side(b,c,mb,(2*shift+1)%b)
                aa,bb=A[0],B[0]
                k=len(aa)*len(bb)
                if not 1<=k<=24: continue
                if not any(x.bit_count()>=3 for x in aa) or not any(x.bit_count()>=3 for x in bb): continue
                g=baseline(n,c,(a,A),(b,B))
                ed,adj=conflict_graph(aa,bb)
                delta=[join(n,aa[i].bit_count(),bb[j].bit_count()) for i,j in ed]
                ss=[scores(n,v) for v in delta]
                minima=[]; witnesses=[]
                for t,v in enumerate(scores(n,g)):
                    d,wit=minimum([s[t] for s in ss],adj)
                    minima.append(v+d); witnesses.append(wit)
                stats["restrictions"]+=1
                stats["exact_minima"]+=len(minima)
                stats["improved_minima"]+=sum(x<y for x,y in zip(minima,scores(n,g)))
                if n==14 and example is None and a!=b and any(adj) and any(witnesses) and any(
                    z and y for z,y in zip(A[1],B[1])
                ):
                    t=max(range(len(minima)),key=lambda t:witnesses[t].bit_count())
                    w=witnesses[t]; gw=g
                    for j,v in enumerate(delta):
                        if w>>j&1: gw=add(gw,v)
                    example=(n,c,a,b,A,B,ed,w,t,g,gw,minima,witnesses)
                if min(minima)<=0:
                    t=next(i for i,v in enumerate(minima) if v<=0)
                    w=witnesses[t]; gw=g
                    for j,v in enumerate(delta):
                        if w>>j&1: gw=add(gw,v)
                    lost=(n,c,a,b,A,B,[ed[j] for j in range(k) if w>>j&1],t,str(cuts(n)[t]),gw,minima[t])
                    break
            if lost: break
        if lost: break
    grand.update(stats)
    print(n,dict(stats),f"{monotonic()-start:.1f}s",flush=True)
    if lost: break
print("TOTAL",dict(grand))
print("EXAMPLE (n,c,a,b,A,B,edges,mask,cut_index,base_gamma,joined_gamma,minima,masks)",example)
print("FIRST LOST (not a counterexample)",lost)
```
