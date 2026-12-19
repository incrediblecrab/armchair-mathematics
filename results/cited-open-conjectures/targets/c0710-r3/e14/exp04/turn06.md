```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt

M = [27171165726605335,55182298232946711,14083094710583879,11547363207282823,
99659754342975495,99092421408719947,92337059515212811,28165647129190411,
23679108194025619,6940121957944339,41940347057619987,55451120203614227,
41940347057621011,43347284411287587,91202876768004163,23234886160662595,
47358238387144717,74530395722563597,74415110176670005,85651955829047845,
81170897389503525,73341825785667781,85577467112753669,84443180227895813]
def inds(m): return tuple(j for j in range(57) if m>>j&1)
def wt(m):
    s=inds(m)
    return (57-s[-1])*(1+(s!=tuple(s[-1]-n for n in reversed(s))))
def canon(s): return min(tuple(n-s[0] for n in s),tuple(s[-1]-n for n in reversed(s)))
assert sum(map(wt,M))==96
hits=[n for n in range(57) if isqrt(1+24*n)**2==1+24*n]
def qbench(L): return sum(n<L for n in hits)
old=[(0,1,3,11,22,25,32,36),(0,1,2,11,17,35),(0,1,11,13,30,45),(0,1,12,23,24)]
def copies(s):
    d=s[-1]
    return {sum(1<<(t+g*n) for n in z) for g in range(1,56//d+1)
            for z in [s,tuple(d-i for i in reversed(s))] for t in range(57-g*d)}
# For the fourth seed the log excludes the configuration, not just windows
# of length 57. For the other three only nonconstant progressions are relevant.
oldm=[copies(s) for s in old]
keep=[]; hist=Counter(); dense_examples={}
for m in M:
    s=inds(m); named=tuple(k for k,ms in enumerate(oldm) if any(m&b==b for b in ms))
    bad=None; tight=None
    for g in range(1,15):
        for r in range(g):
            it=[(n-r)//g for n in s if n%g==r]
            for i,a in enumerate(it):
                for j in range(i+3,len(it)):
                    L=it[j]-a+1; k=j-i+1
                    if 6<=L<=52 and k>qbench(L): bad=(g,r,a,L,k)
                    if L in (8,13,16,23,27,36,41,52) and k==qbench(L):
                        tight=(g,r,a,L,k)
    hist[bool(named),bool(bad),bool(tight)]+=wt(m)
    if bad: dense_examples[m]=bad
    if not named and not bad: keep.append(m)
print("On the 96 placements: (additional named cut, violates proved N<=52 bound, attains a record at its first length):",sorted(hist.items()))
print("Strict subwindow violations by canonical mask (step,residue,start,length,count):",dense_examples)
print("Masks after named/dilated and strict subwindow overlaps:",keep,flush=True)

@lru_cache(None)
def primes(n):
    ps=[]; p=2
    while p*p<=n:
        if n%p==0:
            ps.append(p)
            while n%p==0:n//=p
        p+=1
    return tuple(ps+([n] if n>1 else []))
def insert(D,x):
    while x:
        k=x.bit_length()-1
        if k not in D: D[k]=x;return
        x^=D[k]
@lru_cache(None)
def sym(x,p):
    assert x
    v=0
    while x%p==0:x//=p;v^=1
    return v|((x%8//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))<<1)
@lru_cache(None)
def dual(rows,w):
    return [m for m in range(1,1<<w) if all(not ((m&r).bit_count()&1) for r in rows)]
@lru_cache(None)
def bounds(A,B):
    ps=sorted(set((2,)+primes(A)+primes(B)+primes(B-A)))
    gs=[(p,0) for p in ps if not A*B%p]+[(-1,1)]+[(p,1) for p in ps if not A*(B-A)%p]
    eq={}
    for p in ps:
        w=3 if p==2 else 2
        R=(0,4*A,4*B) if p==2 else (0,A,B)
        D={}
        for x,y in [(A*B,-A),(A,A*(A-B))]:insert(D,sym(x,p)|(sym(y,p)<<w))
        power=1
        while len(D)<w:
            for root in R:
                for u in ((1,3,5,7) if p==2 else range(1,p)):
                    a=root+power*u; b=a-R[1]; c=a-R[2]
                    if a and b and c:
                        v,t=sym(a,p),sym(b,p)
                        if v^t==sym(c,p):insert(D,v|(t<<w))
                        if len(D)==w:break
                if len(D)==w:break
            power*=p
            assert power<=16*p*p*(1+max(R)) or len(D)==w
        cols=[sym(g,p)<<(w*k) for g,k in gs]
        for m in dual(tuple(sorted(D.values())),2*w):
            insert(eq,sum((((m&c).bit_count()&1)<<j) for j,c in enumerate(cols)))
    return len(gs)-len(eq)-2
ps=[p for p in range(5,132) if primes(p)==(p,)]
def ecadd(P,Q,A,B,p):
    if P is None:return Q
    if Q is None:return P
    x,y=P; z,w=Q
    if x==z and (y+w)%p==0:return None
    t=((3*x*x-2*(A+B)*x+A*B)*pow(2*y,-1,p) if x==z else (w-y)*pow(z-x,-1,p))%p
    u=(t*t+A+B-x-z)%p
    return u,(t*(x-u)-y)%p
@lru_cache(None)
def rank4(s):
    b,c,d=[n-s[0] for n in s[1:]]
    A,B=d*(c-b),c*(d-b)
    good=[p for p in ps if A*B*(A-B)%p]
    T=0
    for p in good[:10]:
        qr={x*x%p for x in range(p)}
        T=gcd(T,1+sum((1 if v==0 else 2 if v in qr else 0)
                       for x in range(p) for v in [x*(x-A)*(x-B)%p]))
    for p in good:
        P=(c*d%p,b*c*d%p); R=None
        for _ in range(T): R=ecadd(R,P,A,B,p)
        if R is not None: return (1,bounds(A,B))
    return (0,bounds(A,B))

cover=defaultdict(set)
# Both elliptic quotients have a four-index model: omit e for F,
# omit 0 for ZF (replace Z by 1/Z and divide by Z^4).
for m in keep:
    for s in combinations(inds(m),5):
        if s[-1]-s[0]<=18:cover[canon(s)].add(m)
def weight(ms):return sum(map(wt,ms))
both=[]
for s,ms in cover.items():
    cert=[rank4(s[:k]+s[k+1:]) for k in range(5)]
    # Allow any distinguished e, retaining the leftmost index as 0.
    es=tuple(s[k] for k in range(1,5) if cert[0]==cert[k]==(1,1))
    if es:both.append((weight(ms),s,es,cert))
both.sort(key=lambda t:(-t[0],t[1]))
pairs=Counter()
for s in cover:pairs[rank4(s[:-1]),rank4(s[1:])]+=1
print("Endpoint rank intervals over distinct short shapes:",sorted(pairs.items()))
print("Rank-(1,1) blocks; (distinct placements, shape, eligible e, 5 omission rank intervals):",both[:15])
print("Union with a certified rank-(1,1) choice:",weight(set().union(*(cover[s] for _,s,_,_ in both))) if both else 0)
# If q is a unit mod p the residue a/q may be arbitrary, but its
# Legendre mask must be uniformly square or uniformly nonsquare, allowing zeros.
def slopes(S,p):
    qr={i*i%p for i in range(p)}
    return [(v,sgn) for v in range(p) for sgn in (1,-1)
            if all((v+n)%p==0 or (((v+n)%p in qr)==(sgn==1)) for n in S)]
forced={m:tuple(p for p in [3]+ps if not slopes(inds(m),p)) for m in keep}
if both:
    _,s,es,_=both[0]
    print("Top rank-(1,1) shape",s,"placement masks, weights, forced odd primes through 131:")
    for m in sorted(cover[s]):print(m,wt(m),forced[m])
    print("Forced by the block alone:",[p for p in [3]+ps if not slopes(s,p)])
print("Greedy exact placement coverage by rank-(1,1) shapes:")
uncovered=set(keep)
while uncovered and both:
    _,s,es,_=max(both,key=lambda z:weight(cover[z[1]]&uncovered))
    ms=uncovered&cover[s]
    if not ms:break
    print(s,es,weight(ms),len(ms))
    uncovered-=ms
print("Uncovered placements:",weight(uncovered))
```
