```python
from math import comb
from functools import cache
from collections import Counter

M = 81
@cache
def C(w,j):
    return comb(w,j) if 0 <= j <= w else 0
@cache
def L(w,j):
    return sum(C(w,i) for i in range(min(w,j)+1))
@cache
def K(m,t):
    e = (m-t)%2
    return (1<<e)*L(m-e,(m-t)//2)
@cache
def block(t,k):
    a = t+2*k-1
    # Start with a full boundary star, remove its members disjoint from E, add E.
    return K(a,t)-C(a-1-k,k-1)+1

def traces(c,u,v,k,l,d):
    x,y,z = 1,1<<(d-1),c-d
    for ey in range(d):
        for fx in range(d):
            for i in range(max(0,k-u-ey),min(z,k-ey)+1):
                e = (((1<<i)-1)<<d) | (ey*y)
                for j in range(max(0,l-v-fx),min(z,l-fx)+1):
                    for h in range(max(0,i+j-z),min(i,j)+1):
                        f = ((((1<<h)-1) | (((1<<(j-h))-1)<<i))<<d) | fx
                        yield x,y,e,f

def exact_max(c,u,v,k,l,d):
    full = (1<<c)-1
    @cache
    def weight(side,kind,s,r):
        w,j = (u,k-r) if side==0 else (v,l-c+r)
        radius = (k,l)[side]
        if kind==0: return L(w,j-1)
        if kind==1: return C(w,j)
        if kind==2: return -C(w-radius+s,j)
        return 1
    @cache
    def dot(i,j,se,sf,a,b):
        return sum(C(c-a-b,r-a)*weight(0,i,se,r)*weight(1,j,sf,r)
                   for r in range(a,c-b+1))
    top = (-1,None)
    total = 0
    for x,y,e,f in traces(c,u,v,k,l,d):
        left = ((0,0),(x,0),(x,e),(e,full^e))
        right = ((0,0),(0,y),(f,y),(full^f,f))
        N = 0
        for i,(a,b) in enumerate(left):
            for j,(s,t) in enumerate(right):
                I,O = a|s,b|t
                if not I&O:
                    N += dot(i,j,e.bit_count() if i==2 else 0,
                             f.bit_count() if j==2 else 0,I.bit_count(),O.bit_count())
        if N>top[0]: top = N,(x,y,e,f)
        total += 1
    return *top,total

def star_upper(c,u,v,k,l,d):
    # Both unrestricted stars ignore their own centers; only h overlap bits remain active on both.
    h = c-d
    U,V = u+d-1,v+d-1
    S = (1<<(2-d))*sum(C(h,r)*L(U,k-1-r)*L(V,l-1-h+r)
                        for r in range(max(0,h-l+1),min(h,k-1)+1))
    # Add exception/star, star/exception, and exception/exception, ignoring star deletions.
    eg = L(v,l-1-(c-1-min(k,h)))
    ge = L(u,k-1-(c-1-min(l,h)))
    return S+eg+ge+int(d==2)

selected = {(27,2,2),(40,2,2),(63,2,2),(81,2,2),
            (40,2,5),(63,2,5),(81,2,5),(63,5,5),(81,4,8)}
stats = Counter()
best = {}
unresolved = []
wins = []
for p in range(2,9):
    for q in range(p,9):
        for n in range(p+q,M+1):
            B = max(K(a,p)*K(n-a,q) for a in range(p,n-q+1))
            monitor = (n,p,q) in selected
            stats["parameter triples"] += 1
            for c in range(1,n+1):
                if (c+n-p-q)%2: continue
                # n = p+q+2(k+l)-2-c
                kl = (n+c-p-q+2)//2
                if c>kl: continue
                key = (n,p,q,"c<=2" if c<=2 else "c>=3")
                for k in range(2,kl-1):
                    l = kl-k
                    if p==q and k>l: continue
                    u,v = p+2*k-1-c,q+2*l-1-c
                    if min(u,v)<0: continue
                    H = block(p,k)*block(q,l)//(1<<c)
                    for d in range(1,min(c,2)+1):
                        stats["geometries incl center type"] += 1
                        cutoff = best.get(key,(0,))[0] if monitor else B-1
                        if H<B: stats["Harris strictly below B"] += 1
                        if H<=cutoff: continue
                        U = min(H,star_upper(c,u,v,k,l,d))
                        if H>=B and U<B: stats["star bound additionally below B"] += 1
                        if U<=cutoff: continue
                        N,arg,ct = exact_max(c,u,v,k,l,d)
                        assert N<=U
                        stats["orbits explicitly contracted"] += ct
                        if U>=B:
                            unresolved.append((N-B,n,p,q,k,l,c,d))
                        if monitor and N>best.get(key,(0,))[0]:
                            best[key] = (N,B,(k,l,c,u,v,*arg))
                        if N>=B:
                            wins.append((N-B,n,p,q,N,B,(k,l,c,u,v,*arg)))
print("All n<=81, 2<=p<=q<=8, k,l>=2, nonempty-compatible overlaps:",dict(stats))
print("Geometries needing exact traces to exclude equality or a win:",len(unresolved))
print("Highest N-B among those:",sorted(unresolved,reverse=True)[:6])
print("Equality or win:",wins[:10], "total",len(wins))
print("Selected exact maxima; key, N-B, N, B, (k,l,c,u,v,xmask,ymask,Emask,Gmask)")
for key,(N,B,wit) in sorted(best.items()):
    print(key,N-B,N,B,wit)
```
