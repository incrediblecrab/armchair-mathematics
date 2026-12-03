```python
from math import comb
from functools import lru_cache, cache
from collections import Counter
from time import monotonic

@lru_cache(120000)
def C(w,j):
    return comb(w,j) if 0 <= j <= w else 0

@lru_cache(200000)
def L(w,j):
    if j < 0: return 0
    if j >= w: return 1 << w
    return L(w,j-1) + C(w,j)

@lru_cache(90000)
def bench(p,q,s,e):
    return (1 << e)*max(L(p+2*i,i)*L(q+2*(s-i),s-i) for i in range(s+1))

@cache
def tail(k,l,c):
    D = k+l-c
    s,e = divmod(2*(k+l)-2-c,2)
    T = 4
    while True:
        W = T+2*D-2
        # These are all forward differences, in T=p+q, of an integer
        # polynomial lower bound for (s+1)(B-N), evaluated at T.
        ds = []
        for i in range(s+1):
            if c == 3:
                # With D private errors both boundaries must be active.
                # If neither error meets a PRIVATE exceptional point, each
                # consumes >=2 shared points (E itself, or center + E point).
                # The complementary traces cannot do this on just 3 points.
                count = L(W,D-1-i) + (k+l)*C(W-1,D-1-i)
            else:
                count = L(W,D-i)
            ds.append((1<<e)*C(T,s-i) - (s+1)*(1<<c)*count)
        margin = 4 if c==3 else 3
        if ds[0] >= margin*(s+1) and min(ds)>=0:
            return T
        T *= 2

@lru_cache(60000)
def marginal(t,k):
    a = t+2*k-1
    return 2*L(a-1,k-1)-C(a-1-k,k-1)+1

def bounded(p,q,k,l,c,cut):
    if marginal(p,k)*marginal(q,l) < ((cut+1)<<c):
        return True
    u,v = p+2*k-1-c,q+2*l-1-c
    D = k+l-c
    W = u+v
    U = L(W,D) if c>=4 else L(W,D-1)+(k+l)*C(W-1,D-1)
    if (U<<c) <= cut: return True
    for d in (1,2):
        h = c-d
        S = (1<<(2-d))*sum(C(h,r)*L(u+d-1,k-1-r)*L(v+d-1,l-1-h+r)
                             for r in range(max(0,h-l+1),min(h,k-1)+1))
        U = S+L(v,l-1-(c-1-min(k,h)))+L(u,k-1-(c-1-min(l,h)))+int(d==2)
        if U > cut: return False
    return True

def exact(p,q,k,l,c):
    u,v = p+2*k-1-c,q+2*l-1-c
    full = (1<<c)-1
    @cache
    def val(side,kind,s,r):
        w,b = (u,k) if side==0 else (v,l)
        j = b-(r if side==0 else c-r)
        if kind==0: return L(w,j-1)
        if kind==1: return C(w,j)
        if kind==2: return -C(w-b+s,j)
        return 1
    @cache
    def dot(i,j,se,sf,a,b):
        return sum(C(c-a-b,r-a)*val(0,i,se,r)*val(1,j,sf,r)
                   for r in range(a,c-b+1))
    top = -1
    for d in (1,2):
        x,y,z = 1,1<<(d-1),c-d
        for ey in range(d):
            for fx in range(d):
                for i in range(max(0,k-u-ey),min(z,k-ey)+1):
                    E = (((1<<i)-1)<<d) | (ey*y)
                    for j in range(max(0,l-v-fx),min(z,l-fx)+1):
                        for h in range(max(0,i+j-z),min(i,j)+1):
                            G = ((((1<<h)-1) | (((1<<(j-h))-1)<<i))<<d) | fx
                            A = ((0,0),(x,0),(x,E),(E,full^E))
                            B = ((0,0),(0,y),(G,y),(full^G,G))
                            N = 0
                            for ti,(a,b) in enumerate(A):
                                for tj,(g,f) in enumerate(B):
                                    I,O = a|g,b|f
                                    if not I&O:
                                        N += dot(ti,tj,i+ey if ti==2 else 0,
                                                 j+fx if tj==2 else 0,I.bit_count(),O.bit_count())
                            if N>top: top,arg = N,(x,y,E,G)
    return top,arg

for c in (3,4):
    s,e = divmod(6-c,2)
    N,arg = exact(2,2,2,2,c)
    print("Sharpness anchors (n,p,q,k,l,c,N,B,masks):",
          (4+2*s+e,2,2,2,2,c,N,bench(2,2,s,e),arg),flush=True)

# The upper bounds apply to every placement. Increasing either private
# dimension embeds any old family, so rectangle pruning needs no assumption
# about which placement maximizes N. At an unresolved singleton, enumerate
# all joint trace orbits, without using the rearrangement heuristic.
def examine(k,l,c,stats):
    p0,q0 = max(2,c-2*k+1),max(2,c-2*l+1)
    T = tail(k,l,c)
    s,e = divmod(2*(k+l)-2-c,2)
    margin = 4 if c==3 else 3
    stats["largest T"] = max(stats["largest T"],T)
    stack = [(p0,T-1-q0,q0,T-1-p0)]
    while stack:
        a,b,d,f = stack.pop()
        b,f = min(b,T-1-d),min(f,T-1-a)
        if a>b or d>f: continue
        stats["rectangles"] += 1
        B = bench(a,d,s,e)
        if bounded(b,f,k,l,c,B-margin): continue
        if a==b and d==f:
            N,arg = exact(a,d,k,l,c)
            stats["exact singletons"] += 1
            if N>B-margin:
                stats["exceptions to margin"] += 1
                print("GAP ABOVE TARGET",N-B,(a+d+2*s+e,a,d,k,l,c,N,B,arg),flush=True)
        elif b-a>=f-d:
            m = (a+b)//2
            stack.extend(((a,m,d,f),(m+1,b,d,f)))
        else:
            m = (d+f)//2
            stack.extend(((a,b,d,m),(a,b,m+1,f)))
    stats["completed geometries"] += 1

start = monotonic()
stats = Counter()
for l in range(2,33):
    for k in range(2,l+1):
        for c in range(3,(k+l if l<=16 else 4)+1):
            if monotonic()-start > 235:
                print("Stopped before geometry (k,l,c)=", (k,l,c),
                      "in lexicographic (l,k,c) traversal.", dict(stats), flush=True)
                raise SystemExit
            examine(k,l,c,stats)
    if l in (8,12,16,20,24,28,32):
        print("Completed through l =",l,
              "(all c>=3 for l<=16; c=3,4 thereafter), arbitrary feasible p,q>=2:",
              dict(stats),flush=True)
```
