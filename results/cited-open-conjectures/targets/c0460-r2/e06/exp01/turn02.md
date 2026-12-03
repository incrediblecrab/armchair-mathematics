```python
from pathlib import Path
from time import monotonic
import json
from collections import Counter
from fractions import Fraction

work = Path("/tmp/randic_star_7jewfi45")
code = r'''
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt, lcm

Q = 10**12

@lru_cache(None)
def low(z):
    return isqrt(Q*Q//z)

@lru_cache(None)
def radical(z):
    q = max(i for i in range(1,isqrt(z)+1) if z % (i*i)==0)
    s = z//(q*q)
    return s,s*q  # 1/sqrt(z) = sqrt(s)/(s*q)

@lru_cache(12000)
def factor(vertices):
    # A class consists of vertices with the same (direct degree, final degree).
    # An integral class-pair edge table with the prescribed row sums and
    # simple-graph capacities is sufficient: choose that many distinct pairs
    # per cell. Within a class, transfer an edge from a vertex of excess
    # degree to one of deficient degree, keeping its other endpoint fixed.
    # Their degrees differ by >=2, so an eligible neighbor always exists.
    h = len(vertices)
    classes = sorted(Counter(vertices).items(),
                     key=lambda v:(v[1],min(v[0][0],h-1-v[0][0]),v[0]))
    a,d,n = zip(*[(a,d,n) for (a,d),n in classes])
    m = len(n)
    pairs = [radical(x*y) for x in d for y in d]
    A = lcm(*(den for s,den in pairs))
    ss = sorted({s for s,den in pairs})
    e = sum(a[i]*n[i] for i in range(m))//2
    bits = max(1,(A*max(1,e)).bit_length())
    mask = (1<<bits)-1
    shift = {s:i*bits for i,s in enumerate(ss)}
    def weight(i,j):
        s,den = radical(d[i]*d[j])
        return low(d[i]*d[j]), (A//den)<<shift[s]
    weights = [[weight(i,j) for j in range(m)] for i in range(m)]
    def better(x,y):
        if y is None: return True
        if abs(x[0]-y[0])>e: return x[0]<y[0]
        if x[1]==y[1]: return False
        # Compare distinct sums of squarefree radicals by refining intervals.
        delta = [((x[1]>>shift[s])&mask)-((y[1]>>shift[s])&mask) for s in ss]
        prec = Q
        while True:
            lower = upper = 0
            for z,s in zip(delta,ss):
                v = isqrt(s*prec*prec)
                u = v+(v*v!=s*prec*prec)
                lower += z*(v if z>=0 else u)
                upper += z*(u if z>=0 else v)
            if upper<0: return True
            if lower>0: return False
            prec *= prec

    @lru_cache(None)
    def opt(rem):
        i = m-len(rem)
        if not rem: return (0,0)
        N = sum(n[i+1:])
        bounds = []
        for j in range(i+1,m):
            r = rem[j-i]
            lo,hi = max(0,r-n[j]*(N-1)), min(r,n[i]*n[j])
            if lo>hi: return None
            bounds.append((lo,hi))
        lows,highs = [0]*(len(bounds)+1),[0]*(len(bounds)+1)
        for t in reversed(range(len(bounds))):
            lows[t] = lows[t+1]+bounds[t][0]
            highs[t] = highs[t+1]+bounds[t][1]
        r = rem[0]
        dlo = max(0,(r-highs[0]+1)//2)
        dhi = min(n[i]*(n[i]-1)//2,(r-lows[0])//2)
        best = None
        rest = list(rem[1:])
        def fill(t,left,value,sig):
            nonlocal best
            if t==len(bounds):
                assert left==0
                sub = opt(tuple(rest))
                if sub is not None:
                    cand = (value+sub[0],sig+sub[1])
                    if better(cand,best): best=cand
                return
            lo,hi = bounds[t]
            v,s = weights[i][i+t+1]
            for x in range(max(lo,left-highs[t+1]),min(hi,left-lows[t+1])+1):
                rest[t] = rem[t+1]-x
                fill(t+1,left-x,value+x*v,sig+x*s)
        v,s = weights[i][i]
        for x in range(dlo,dhi+1):
            fill(0,r-2*x,x*v,x*s)
        return best
    res = opt(tuple(x*y for x,y in zip(a,n)))
    opt.cache_clear()
    assert res is not None
    v,sig = res
    exact = tuple((s,F((sig>>shift[s])&mask,A)) for s in ss
                  if (sig>>shift[s])&mask)
    return v,exact

def certify(k,P):
    P = [tuple(x) for x in P]
    K = 2*k-2
    h,g,D = len(P),max(a for c,b,a in P),max(c+b for c,b,a in P)
    v,W = factor(tuple(sorted((a,c+b) for c,b,a in P)))
    L = 3*(h-1-g)+min(g,2)
    target = (L+1)//2+1
    Rlo = F(v+sum((c-a)*low(2*(c+b))+b*low(c+b) for c,b,a in P),Q)
    e = sum(a for c,b,a in P)//2
    Hlo = max(F(D),k-e+sum(b+(F(a,a+1) if a<3 else
                  1+F((a-3)*(c-2),K)) for c,b,a in P))
    Sdir = sum(F(a,c+b) for c,b,a in P)-F(2*v,Q)
    Snon = F(sum((c-a)*(low(2)+1-low(c+b))**2 +
                 b*(Q-low(c+b))**2 for c,b,a in P),Q*Q)
    return Rlo-target,Hlo-Sdir-Snon,W
'''
(work/"factor.py").write_text(code)
exec(code)

start = monotonic()
for k in (55,56):
    counts = Counter()
    worst = [None,None]
    complete = True
    with (work/f"k{k}.jsonl").open() as f:
        for i,line in enumerate(f,1):
            if k==56 and monotonic()-start>160:
                complete = False
                break
            P,_,_ = json.loads(line)
            rm,dm,W = certify(k,P)
            counts[(rm>=0,dm>=0)] += 1
            for j,x in enumerate((rm,dm)):
                if worst[j] is None or x<worst[j][0]:
                    worst[j]=(x,sorted(Counter(map(tuple,P)).items()),W)
    print("rank",k,"complete",complete,"(star passes, defect passes)",dict(counts))
    for label,row in zip(("least Rlo-(ceil(L/2)+1)","least Hlo-Supper"),worst):
        if row:
            x,P,W=row
            print(label,str(x),"profile",P,
                  "W=sum(coef*sqrt(s))",[(s,str(coef)) for s,coef in W])
    print("seconds",round(monotonic()-start,2),flush=True)
```
