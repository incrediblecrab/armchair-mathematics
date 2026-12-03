```python
from math import comb, lcm
from fractions import Fraction
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

# Continue the same missing-mode upper bound through larger cardinalities.
# The Pareto tables below do not assume any coordinate symmetry of B.
# Include ALL possible ranks in projected Sauer when q reaches 64.
Q = 85
E,U = 36,84
INF = 200
start = monotonic()

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def kk(n,r,step):
    v = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while C(a+1,i)<=n:
            a += 1
        n -= C(a,i)
        v += C(a,i+step)
    return v

def pareto(xs):
    best = [INF]*(U+1)
    ans = []
    for e,u,v in sorted(set(xs)):
        if best[u]>v:
            ans.append((e,u,v))
            for j in range(u,U+1):
                best[j] = min(best[j],v)
    return tuple(ans)

small = defaultdict(set)
for r in range(6):
    pts = range(1<<r)
    inc = [sum(1<<a for a in pts if a&b not in (a,b)) for b in pts]
    probes = [s for s in pts if 2<=s.bit_count()<=4]
    def visit(P,B):
        if B:
            var = 0
            for b in B:
                var |= b^B[0]
            if var==(1<<r)-1:
                h = Counter(s.bit_count() for s in probes
                            if len({a&s for a in B})==1<<s.bit_count())
                small[r,len(B)].add((h[2],h[3],h[4]))
        while P:
            b = P&-P
            P ^= b
            a = b.bit_length()-1
            visit(P&inc[a],B+(a,))
    visit((1<<len(pts))-1,())
tab = {key:pareto(v) for key,v in small.items()}

@lru_cache(None)
def countspace(r):
    # Each row: h2,h3,h4, least cardinality to shatter a largest face,
    # ballot upper cardinality, and the total projected Sauer capacity
    # with respectively no rank 5, up to 5, up to 6.
    weights = [Fraction(C(r,i)-C(r,i-1),C(r,i)) if i<=r//2 else Fraction(0)
               for i in range(5)]
    den = lcm(*(x.denominator for x in weights))
    w = [int(x*den) for x in weights]
    arr = []
    for e in range(C(r,2)+1):
        for u in range(min(C(r,3),kk(e,2,1))+1):
            for v in range(min(C(r,4),kk(u,3,1))+1):
                if 189*max(e,6)+144*max(u,4)+42*max(v,1)>=252*Q-2268:
                    break
                if r==9 and (not v or v>115):
                    continue
                f5 = min(C(r,5),kk(v,4,1))
                f6 = min(C(r,6),kk(f5,5,1))
                p4 = r+(r-1)*r+(r-2)*e+(r-3)*u+(r-4)*v
                p5 = p4+(r-5)*f5
                ball = (w[0]+w[1]*r+w[2]*e+w[3]*u+w[4]*v)//den
                arr.append((e,u,v,16 if v else 8 if u else 4 if e else 1,
                            ball,p4//r,p5//r,(p5+(r-6)*f6)//r))
    return np.array(arr,dtype=np.int32).reshape((-1,8))

# Stronger than freely overlapping child witnesses: the full common
# link at the split point is a down-set. For chosen lower witnesses,
# the number that can be shared at rank four is at most the KK growth
# of the ACTUAL common triple count, and similarly at rank three.
# Enumerate actual common counts only up to the largest useful values:
# truncate BOTH children's chosen shared witnesses instead by taking a
# common subcomplex. To avoid any assumption on truncation, enumerate
# all possible counts i,j, even above the children's lower bounds.
@lru_cache(maxsize=60000)
def joins(A,B,d,marked):
    ae,au,av = A
    ce,cu,cv = B
    if marked and d<3:
        return ()
    raw = []
    for i in range(3 if marked else 0,C(d,2)+1):
        e = d+max(i,ae,ce,ae+ce-i)
        if e>E:
            continue
        for j in range(1 if marked else 0,min(C(d,3),kk(i,2,1))+1):
            u = i+max(j,au,cu,au+cu-j)
            v = j+max(av,cv,av+cv-min(C(d,4),kk(j,3,1)))
            if u<=U and v<=126:
                raw.append((e,u,v))
    return pareto(raw)

def lookup(raw,e,u,v):
    if not raw:
        return np.zeros(len(e),dtype=bool)
    t = np.full((E+1,U+1),INF,dtype=np.int16)
    a,b,c = np.array(list(raw)).T
    np.minimum.at(t,(a,b),c)
    np.minimum.accumulate(t,axis=0,out=t)
    np.minimum.accumulate(t,axis=1,out=t)
    return t[e,u]<=v

def compute(r,n):
    V = countspace(r)
    V = V[(V[:,3]<=n)&(V[:,4]>=n)&(V[:,5+int(n>=32)+int(n>=64)]>=n),:3]
    if r==9:
        V = V[189*V[:,0]+144*V[:,1]+42*V[:,2]<252*n-2268]
    if not len(V):
        return 0,[],()
    es,us,vs = V.T
    # At least s(v) vertices belong to a shattered four-set when there
    # are v such probes. Likewise for triangles, even if not in a four.
    sv = np.searchsorted([C(i,4) for i in range(r+1)],vs)
    su = np.searchsorted([C(i,3) for i in range(r+1)],us)
    has = np.zeros(len(V),dtype=bool)
    low = np.full(len(V),r+1,dtype=np.int16)
    high = np.full(len(V),-1,dtype=np.int16)
    lm = low.copy()
    openk = []
    for k in range(n//2,0,-1):
        main = set()
        for d in range(r):
            raw,marked = set(),set()
            for x in range(d,r):
                AA = tab.get((x,n-k),())
                if not AA:
                    continue
                for y in range(d,r-x+d):
                    BB = tab.get((y,k),())
                    if not BB:
                        continue
                    for a in AA:
                        for b in BB:
                            aa,bb = (a,b) if a<=b else (b,a)
                            z = joins(aa,bb,d,False)
                            raw.update(z)
                            if y==d:
                                main.update(z)
                            if d>=3:
                                marked.update(joins(aa,bb,d,True))
            ok = lookup(raw,es,us,vs)
            low[ok] = np.minimum(low[ok],d)
            high[ok] = np.maximum(high[ok],d)
            if marked:
                mk = lookup(marked,es,us,vs)
                lm[mk] = np.minimum(lm[mk],d)
        ok = lookup(main,es,us,vs)
        # All sv designated vertices have marked feasible splits, and
        # at least max(su-sv,0) further degree-two charges are valid
        # when only sv vertices are charged at the marked rate.
        minsum = (r*low+sv*(np.maximum(lm,low)-low)+
                  np.maximum(0,su-sv)*np.maximum(0,2-low))
        ok &= (minsum<=2*es)&(r*high>=2*es)&((vs==0)|(lm<r))
        has |= ok
        if r==9 and np.any(ok):
            openk.append((k,int(ok.sum())))
    return len(V),openk,pareto(tuple(map(int,x)) for x in V[has])

for r in (6,7,8,9):
    points = 0
    for n in (range(2,min(C(r,r//2),Q-1)+1) if r<9 else range(25,Q+1)):
        size,ks,front = compute(r,n)
        tab[r,n] = front
        points += len(front)
        if r==9:
            print("q",n,"initial",size,"open k/count",ks,"front",front[:8],
                  "elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>273:
            break
    print("r",r,"last n",n,"envelope size",points,"seconds",round(monotonic()-start,1),
          flush=True)
    if monotonic()-start>273:
        break
```
