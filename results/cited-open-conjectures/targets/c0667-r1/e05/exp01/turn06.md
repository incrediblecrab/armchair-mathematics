```python
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import floor, ceil
import sympy as sp

BITS = 76
Q = 1 << (BITS+1)

def attach(G, p=None):
    v = len(G)
    G.append([])
    if p is not None:
        G[v].append(p)
        G[p].append(v)
    return v

def link(G,a,b):
    G[a].append(b)
    G[b].append(a)

def build(t,k,d,via):
    G = []
    def stem():
        h = c = attach(G)
        for _ in range(k): attach(G,h)
        for _ in range(d): c = attach(G,c)
        return c
    c = stem()
    for i in range(t):
        center = attach(G,attach(G,c))
        leaves = [attach(G,center) for _ in range(t-1)]
        if i == 0: a = leaves[0] if via else center
    c = stem()
    for _ in range(t-1): attach(G,c)
    center = attach(G,c)
    b = [attach(G,center) for _ in range(t)][0]
    link(G,a,b)
    return G,a,b

def redistribution(n,k,j):
    G = []
    ell = n-2*k
    for v in range(ell): attach(G,v-1 if v else None)
    for v,m in ((0,k-j),(ell-1,k-j),(1,j),(ell-2,j)):
        for _ in range(m): attach(G,v)
    return G

def rooted(G,v,p=-1):
    return tuple(sorted(rooted(G,u,v) for u in G[v] if u != p))

@lru_cache(None)
def size(S):
    return 1+sum(map(size,S))

def key(G):
    return min(rooted(G,v) for v in range(len(G)))

# Principal-pivot Sturm count at x=q/Q. The odd numerator precludes
# zero pivots: every unscaled principal minor is monic over Z.
def above(S,q):
    @lru_cache(None)
    def visit(C):
        p,d,c = q,1,0
        for child in C:
            h,e,cc = visit(child)
            p,d = p*h-Q*Q*d*e,d*h
            c += cc
        return p,d,c+((p<0)!=(d<0))
    return visit(S)[2]

@lru_cache(None)
def interval(S,rank):
    l,r = 0,16*(Q//2)
    while r-l > 1:
        m = (l+r)//2
        if above(S,2*m+1) >= rank: l=m
        else: r=m
    a,b = 2*l+1,2*r+1
    assert above(S,a) >= rank > above(S,b)
    return a,b

def roots_gap(S):
    a,b = interval(S,1)
    c,d = interval(S,2)
    assert a>d
    return ((a,b),(c,d)),(a-d,b-c)

y = sp.Symbol("y")
Y = sp.Poly(y,y,domain=sp.ZZ)
ONE = Y**0
@lru_cache(None)
def head(S):
    p,d = ONE+Y,ONE
    for child in S:
        h,e = head(child)
        p,d = p*h-Y*d*e,d*h
    return p,d

@lru_cache(None)
def energy(S):
    p,d = head(S)
    choices = []
    for h,m in (p-Y*d).factor_list()[1]:
        iv = [pair for pair,_ in h.intervals(eps=sp.Rational(1,2**70))
              if 0 < pair[0] <= pair[1] < 1]
        if iv: choices.append((iv[0],tuple(h.all_coeffs())))
    choices.sort()
    assert len(choices)<2 or choices[0][0][1] < choices[1][0][0]
    return choices[0][1] if choices else None

def matched(G):
    for v in range(len(G)):
        if len(G[v])<3: continue
        for u in G[v]:
            prev,w = v,u
            while len(G[w])==2:
                s,z = G[w]
                prev,w = w,(z if s==prev else s)
            if w<=v or len(G[w])<3: continue
            H,J = rooted(G,v,u),rooted(G,w,prev)
            h,j = sorted((size(H),size(J)))
            if 5<=h<j<=10 and energy(H) is not None and energy(H)==energy(J):
                return True
    return False

def offcenter(G,a,b,gc):
    n=len(G)
    for v in range(n):
        for u in G[v]:
            if u<=v or {u,v}=={a,b}: continue
            H,J=rooted(G,v,u),rooted(G,u,v)
            if min(size(H),size(J))<n//2-1: continue
            h,h1=interval(H,1)
            j,j1=interval(J,1)
            lows=[h-j1,j-h1]
            highs=[h1-j,j1-h]
            if max(lows)>gc[1]: continue
            for S,r,r1 in ((H,h,h1),(J,j,j1)):
                e,e1=interval(tuple(sorted(S+((),))),1)
                lows.append(e-r1)
                highs.append(e1-r)
            if max(lows)>gc[1]: continue
            assert max(highs)<gc[0] and (h>j1 or j>h1)
            return True
    return False

totals=Counter()
records=[]
for n in range(22,36,2):
    oldsym=set()
    com=[]
    for j in range(n//2):
        S=key(redistribution(n,j,0))
        oldsym.add(S)
        com.append(roots_gap(S))
        if n-2*j>=4:
            for i in range(1,j): oldsym.add(key(redistribution(n,j,i)))
    j=min(range(len(com)),key=lambda i:com[i][1][1])
    cr,cg=com[j]
    assert all(i==j or cg[1]<v[1][0] for i,v in enumerate(com))
    seen=set()
    counts=Counter()
    for t in range(2,13):
        s=(n-t*(t+3))//2-1
        for k in range(s+1):
            d=s-k
            for via in (0,1):
                G,a,b=build(t,k,d,via)
                S=key(G)
                assert len(G)==n
                if S in seen:
                    counts["duplicate"]+=1
                    continue
                seen.add(S)
                H,J=rooted(G,a,b),rooted(G,b,a)
                if S in oldsym:
                    reason="old reflection"
                elif n<=28 and 9<=size(J)<size(H)<=14:
                    reason="old resonant edge"
                elif offcenter(G,a,b,cg):
                    reason="old unequal-radius cut"
                elif matched(G):
                    reason="old matched heads"
                else:
                    reason="new"
                    iv,g=roots_gap(S)
                    lo,hi=Fraction(g[0],cg[1]),Fraction(g[1],cg[0])
                    rec=(n,t,k,d,via,j,iv,g,cr,cg)
                    records.append((lo,hi,rec))
                    if lo<=1: print("NOT A CERTIFIED LOSS:",rec,flush=True)
                counts[reason]+=1
    totals.update(counts)
    rs=[r for r in records if r[2][0]==n]
    if rs:
        lo,hi,rec=min(rs,key=lambda r:r[1])
        print(n,dict(counts),"closest new (n,t,k,d,via,j):",rec[:6],
              "millionths of ratio:",floor(10**6*lo),ceil(10**6*hi))
    else: print(n,dict(counts))
print("total classifications:",dict(totals))
for via in (0,1):
    subset=[r for r in records if r[2][4]==via]
    lo,hi,rec=min(subset,key=lambda r:r[1])
    assert all(r[2]==rec or hi<r[0] for r in subset)
    print("minimum new for via=",via,"ratio bounds in millionths:",
          floor(10**6*lo),ceil(10**6*hi),"root/gap endpoint denominator:",Q,
          "record (n,t,k,d,via,j,T roots,T gap,C roots,C gap):",rec)
print("new strict losses:",sum(lo>1 for lo,hi,rec in records))
```
