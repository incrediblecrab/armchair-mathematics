```python
from math import isqrt, lcm
from fractions import Fraction as F
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import signal
import networkx as nx

def mixed(k):
    K, T = 2*k-2, 1000
    scale = 6*K
    top = K+3
    u = [0]+[isqrt(T*T//d) for d in range(1,top+1)]
    y = [max(0,u[2]-x-1) for x in u]
    p = {3:13}
    for d in range(4,top+1):
        p[d] = min(2*y[3]*y[d]//T-13,(2*y[4]*y[d]-y[4]**2)//T)
    assert all(T*(p[i]+p[j]) <= 2*y[i]*y[j] for i in p for j in range(i,top+1))
    by_d, zeros = defaultdict(list), []
    for c in range(2,K+3):
        for b in (0,1):
            if (c,b)==(2,0): continue
            d,s = c+b,c-2
            B = (c*(u[2]+1-u[d])**2+b*(T-u[d])**2+T-1)//T
            for a in range(c+1):
                sw = scale*a//(a+1) if a<3 else scale+6*(a-3)*s
                v = scale*(B-a*p[d]+260*a-520*b)-520*sw
                (by_d[d] if s else zeros).append((s,v,(c,b,a)))
    assert all(v<0 for _,v,_ in zeros)
    options,best = [],[None]*(K+1)
    for D in range(3,top+1):
        for s,v,t in by_d[D]:
            options.append((s,v,t))
            if best[s] is None or v>best[s]: best[s]=v
        target = scale*(480*D+520*k)
        singles = [(s,v) for s,v in enumerate(best) if v is not None]
        if not any(K*v>target*s for s,v in singles): continue
        dp = [0]
        for j in range(1,K+1):
            dp.append(max(v+dp[j-s] for s,v in singles if s<=j))
        if dp[K]<=target: continue
        viable = sorted((s,v,t) for s,v,t in options if v+dp[K-s]>target)
        path = []
        def finish(j,score,parity):
            if j==len(zeros):
                if not parity: yield tuple(path)
                return
            _,v,t = zeros[j]
            n = (score-target-1)//(-v)
            for i in range(n+1):
                yield from finish(j+1,score+i*v,parity^((i*t[2])&1))
                if i<n: path.append(t)
            if n: del path[-n:]
        def rec(start,left,score,parity,hit):
            if not left:
                if hit: yield from finish(0,score,parity)
                return
            for j in range(start,len(viable)):
                s,v,t = viable[j]
                if s>left: break
                if score+v+dp[left-s]<=target: continue
                path.append(t)
                yield from rec(j,left-s,score+v,parity^(t[2]&1),hit or t[0]+t[1]==D)
                path.pop()
        yield from rec(0,K,0,0,False)

Q = 10**12
@lru_cache(None)
def low(z): return isqrt(Q*Q//z)

@lru_cache(None)
def radical(z):
    q = max(i for i in range(1,isqrt(z)+1) if z%(i*i)==0)
    s = z//(q*q)
    return s,s*q

@lru_cache(12000)
def factor(vertices):
    # Solve the minimum-cost f-factor on classes of identical (a,d).
    # Simple-pair capacities and exact class degree totals suffice: initially
    # choose any distinct pairs per cell; within one class move a neighbor
    # from an excess vertex to a deficient one. Their degree gap is >=2, so
    # a movable neighbor distinct from both exists. Cell totals are preserved.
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
        if len(rem)==1:
            r = rem[0]
            if r%2 or not 0<=r<=n[i]*(n[i]-1): return None
            v,s = weights[i][i]
            return (r//2*v,r//2*s)
        N = sum(n[i+1:])
        bounds = []
        for j in range(i+1,m):
            r = rem[j-i]
            lo,hi = max(0,r-n[j]*(N-1)),min(r,n[i]*n[j])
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
    exact = tuple((s,F((sig>>shift[s])&mask,A)) for s in ss if (sig>>shift[s])&mask)
    return v,exact

def certify(k,P):
    h,g,D = len(P),max(a for c,b,a in P),max(c+b for c,b,a in P)
    v,W = factor(tuple(sorted((a,c+b) for c,b,a in P)))
    L = 3*(h-1-g)+min(g,2)
    target = (L+1)//2+1
    Rlo = F(v+sum((c-a)*low(2*(c+b))+b*low(c+b) for c,b,a in P),Q)
    e = sum(a for c,b,a in P)//2
    Hlo = max(F(D),k-e+sum(b+(F(a,a+1) if a<3 else
                  1+F((a-3)*(c-2),2*k-2)) for c,b,a in P))
    Sdir = sum(F(a,c+b) for c,b,a in P)-F(2*v,Q)
    Snon = F(sum((c-a)*(low(2)+1-low(c+b))**2+
                 b*(Q-low(c+b))**2 for c,b,a in P),Q*Q)
    return Rlo-target,Hlo-Sdir-Snon,W

class BatchLimit(Exception): pass
def stop(*unused): raise BatchLimit()
signal.signal(signal.SIGALRM,stop)
signal.alarm(250)
start = monotonic()
for k in (55,56,57):
    count = 0
    counts = Counter()
    worst = [None,None]
    unresolved = []
    complete = True
    try:
        for P in mixed(k):
            count += 1
            if not nx.is_graphical([a for c,b,a in P],method="eg"): continue
            rm,dm,W = certify(k,P)
            counts[(rm>=0,dm>=0)] += 1
            if max(rm,dm)<0 and len(unresolved)<3:
                unresolved.append(sorted(Counter(P).items()))
            for j,x in enumerate((rm,dm)):
                if worst[j] is None or x<worst[j][0]:
                    worst[j]=(x,sorted(Counter(P).items()),W)
    except BatchLimit:
        complete = False
    print("rank",k,"complete",complete,"positive even visited",count,
          "(star passes, defect passes)",dict(counts))
    for label,row in zip(("least Rlo-(ceil(L/2)+1)","least Hlo-Supper"),worst):
        if row:
            x,P,W=row
            print(label,str(x),"profile",P,
                  "W=sum(coef*sqrt(s))",[(s,str(coef)) for s,coef in W])
    print("first unresolved",unresolved,"elapsed",round(monotonic()-start,2),flush=True)
    if not complete or counts[(False,False)]: break
signal.alarm(0)
```
