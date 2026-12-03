```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from time import monotonic

# Self-contained: no files or state from earlier runs.
DEPTH = 5
NBIT = 10
BASE = 1 << NBIT
TILTS = (-8, -3, -1, 0, 1, 3, 8)
START = monotonic()

def edge(a, b):
    return (a, b) if a < b else (b, a)

def crosses(p, q):
    a, b = p
    c, d = q
    return a < c < b < d or c < a < d < b

@lru_cache(None)
def triang(a, b):
    if b-a < 2:
        return ((),)
    return tuple(tuple(sorted(L+R+((a,k),)*(k>a+1)+((k,b),)*(b>k+1)))
                 for k in range(a+1,b) for L in triang(a,k) for R in triang(k,b))

def canonical(T, N):
    return min(tuple(sorted(edge((u+d*a)%N,(u+d*b)%N) for a,b in T))
               for u in range(N) for d in (-1,1))

def mul(A, B):
    C = {}
    for x, a in A.items():
        for y, b in B.items():
            k = x+y
            C[k] = C.get(k,0)+a*b
    return C

def enc(v):
    return sum(a << (NBIT*i) for i,a in enumerate(v))

def dec(k, n):
    v = []
    for _ in range(n):
        a = (k+BASE//2)%BASE-BASE//2
        v.append(a)
        k = (k-a)//BASE
    assert k == 0
    return tuple(v)

def expansions(T):
    n = len(T)
    N = n+3
    @lru_cache(None)
    def p(e):
        a,b = e
        if b-a in (1,N-1):
            return {0:1}
        if e in T:
            return {1 << (NBIT*T.index(e)):1}
        k = next(k for k,f in enumerate(T) if crosses(e,f))
        c,d = T[k]
        A = mul(p(edge(a,c)),p(edge(b,d)))
        for x,v in mul(p(edge(a,d)),p(edge(b,c))).items():
            A[x] = A.get(x,0)+v
        return {x-(1 << (NBIT*k)):v for x,v in A.items()}

    for a,b,c,d in combinations(range(N),4):
        A = mul(p((a,b)),p((c,d)))
        for x,v in mul(p((a,d)),p((b,c))).items():
            A[x] = A.get(x,0)+v
        assert A == mul(p((a,c)),p((b,d)))
    return {e:{dec(x,n):v for x,v in p(e).items()}
            for e in combinations(range(N),2) if e[1]-e[0] not in (1,N-1)}

class Finding(Exception):
    pass

def analyze(T,P,U,V,v,w,pivot,F,stats,best):
    n = len(T)
    i,j = pivot
    det = v[i]*w[j]-v[j]*w[i]
    def split(x):
        s = (x[i]*w[j]-x[j]*w[i])//det
        h = (v[i]*x[j]-v[j]*x[i])//det
        r = tuple(a-s*b-h*c for a,b,c in zip(x,v,w))
        assert not r[i] and not r[j]
        return r,s,h

    directions = []
    for ax in range(n):
        d,_,_ = split(tuple(int(k==ax) for k in range(n)))
        u = next((k for k,a in enumerate(d) if a),None)
        directions.append((enc(d),u,d[u] if u is not None else 0))
    data = {p:[(*split(x),a) for x,a in P[p].items()] for p in F}
    max_coord = max((max(map(abs,r)) for D in data.values() for r,s,h,a in D),default=0)
    max_step = max(max(map(abs,dec(g,n))) for g,_,_ in directions)
    # Includes the canonical representatives used to recognize long gaps.
    assert (DEPTH*max_coord+2)*(1+max_step)+2*max_step < BASE//2

    def span(D,k):
        vals = [row[k] for row in D]
        return max(vals)-min(vals)
    ds = max((span(D,1) for D in data.values()),default=0)
    dh = max((span(D,2) for D in data.values()),default=0)
    stride = 2*DEPTH*ds+1
    mass = max((sum(P[p].values()) for p in F),default=1)
    bits = (mass**(2*DEPTH)).bit_length()+1
    modulus = (1<<bits)-1
    digits = 2*DEPTH*(ds+stride*dh)+1
    signmask = ((1<<(digits*bits))-1)//modulus << (bits-1)
    bias = enc((BASE//2,)*n)
    factors = {}
    for p,D in data.items():
        s0 = min(s for r,s,h,a in D)
        h0 = min(h for r,s,h,a in D)
        A = {}
        for r,s,h,a in D:
            k = enc(r)
            A[k] = A.get(k,0)+(a << (bits*((s-s0)+stride*(h-h0))))
        factors[p] = A

    def visit(word,allowed,A):
        stats["degree_"+str(len(word))] += 1
        masses = {r:a%modulus for r,a in A.items()}
        for axis,(g,u,du) in enumerate(directions):
            if not g:
                stats["geometric_equality_classes"] += len(A)
                continue
            starts = {}
            for r,left in A.items():
                if r-g not in A:
                    q = ((((r+bias) >> (NBIT*u)) % BASE)-BASE//2)//du
                    line = r-q*g
                    if line in starts:
                        raise Finding(("projected support gap",T,U,V,v,w,word,
                                       axis+1,dec(starts[line],n),dec(r,n)))
                    starts[line] = r
                right = A.get(r+2*g)
                if right is None:
                    continue
                stats["occupied_flank_classes"] += 1
                center = A.get(r+g,0)
                lr = left*right
                cc = center*center
                diff = cc-lr
                if not diff:
                    stats["identities"] += 1
                elif diff > 0 and not (diff & signmask):
                    # Every coefficient of C^2-LR is >=0 and at least one is >0.
                    stats["coefficientwise_strict"] += 1
                else:
                    stats["requires_tilt_evaluation"] += 1
                    terms = []
                    L,C = lr,cc
                    k = 0
                    while L or C:
                        a = (C&modulus)-(L&modulus)
                        if a:
                            terms.append((k%stride,k//stride,a))
                        L >>= bits
                        C >>= bits
                        k += 1
                    for m,h in product(TILTS,repeat=2):
                        weighted = [(m*s+h*t,a) for s,t,a in terms]
                        lo = min(wt for wt,a in weighted)
                        if sum(a << (wt-lo) for wt,a in weighted) < 0:
                            raise Finding(("strict tilted inequality",T,U,V,v,w,
                                           word,axis+1,dec(r+g,n),
                                           "log2(z),log2(t)",-m,-h))
                L,C,R = masses[r],masses.get(r+g,0),masses[r+2*g]
                if C and L*R*best[1] > C*C*best[0]:
                    d = gcd(L*R,C*C)
                    best[:] = [L*R//d,C*C//d,
                               (T,U,V,word,axis+1,dec(r+g,n),(L,C,R))]
            stats["nongeometric_projected_lines"] += len(starts)
        if len(word)<DEPTH:
            for k,p in enumerate(allowed):
                visit(word+(p,),tuple(q for q in allowed[k:] if not crosses(p,q)),
                      mul(A,factors[p]))

    visit((),F,{0:1})

def run():
    for n in (5,6):
        N = n+3
        seeds = sorted({canonical(T,N) for T in triang(0,N-1)})
        stats = Counter()
        best = [0,1,None]
        for si,T in enumerate(seeds):
            P = expansions(T)
            flips = [next(p for p in P if p not in T and
                          [a for a,e in enumerate(T) if crosses(p,e)]==[k])
                     for k in range(n)]
            def shift(p):
                a,b = sorted(P[p])
                assert P[p][a] == P[p][b] == 1
                return tuple(y-x for x,y in zip(a,b))
            for k,l in combinations(range(n),2):
                U,V = flips[k],flips[l]
                if crosses(U,V):
                    continue
                v,w = shift(U),shift(V)
                if not any(a*b for a,b in zip(v,w)):
                    continue
                minors = [(v[i]*w[j]-v[j]*w[i],i,j) for i,j in combinations(range(n),2)]
                if not any(d for d,i,j in minors):
                    continue
                pivot = next((i,j) for d,i,j in minors if abs(d)==1)
                F = tuple(p for p in P if p not in T and p not in (U,V)
                          and not crosses(p,U) and not crosses(p,V))
                analyze(T,P,U,V,v,w,pivot,F,stats,best)
                stats["completed_pairs"] += 1
            if (si+1)%5 == 0:
                print("progress",n,si+1,len(seeds),"pairs",stats["completed_pairs"],
                      "seconds",round(monotonic()-START,1),flush=True)
            if monotonic()-START > 250 and si+1 < len(seeds):
                print("TIME CHECKPOINT",n,"next seed index",si+1,
                      "stats",dict(stats),"best unit ratio",best,flush=True)
                return
        print("COMPLETE A"+str(n),"triangulations",len(triang(0,N-1)),
              "representatives",len(seeds),"stats",dict(stats),
              "best unit ratio excluding geometric directions",best,flush=True)

try:
    run()
except Finding as f:
    print("CANDIDATE TO RECONSTRUCT:",f.args[0],flush=True)
```
