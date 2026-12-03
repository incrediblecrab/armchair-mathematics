```python
from functools import lru_cache
from math import comb
from collections import Counter

@lru_cache(120000)
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

@lru_cache(120000)
def L(n, j):
    return sum(C(n, i) for i in range(min(n, j) + 1))

@lru_cache(50000)
def product_count(p, q, s, e):
    return (1 << e) * max(L(p+2*i, i)*L(q+2*(s-i), s-i) for i in range(s+1))

# Up to exchanging coordinates, an error family prefers its center, then E,
# then ordinary points among errors of a fixed size. Moving an E point from
# private to ordinary shared cannot hurt: the other test is a down-set on
# its errors, hence prefers a shared hole on the left (a shared one on the
# right). Inside C, opposite preference orders maximize the complementary
# trace dot product by pairwise rearrangement.
def canonical(c, k, l):
    se, sf = min(k,c-1), min(l,c-1)
    return 1, 1 << (c-1), ((1<<se)-1)<<1, ((1<<sf)-1)<<(c-1-sf)

def evaluator(c, k, l, args):
    x,y,e,f = args
    full = (1<<c)-1
    se,sf = e.bit_count(),f.bit_count()
    terms = []
    for i,(a,b) in enumerate(((0,0),(x,0),(x,e),(e,full^e))):
        for j,(d,g) in enumerate(((0,0),(0,y),(f,y),(full^f,f))):
            if (a|d)&(b|g): continue
            one, zero = (a|d).bit_count(), (b|g).bit_count()
            for r in range(one,c-zero+1):
                if r<=k and c-r<=l:
                    terms.append((4*r+i,4*(c-r)+j,C(c-one-zero,r-one)))
    @lru_cache(512)
    def weights(w,radius,t):
        out = []
        for r in range(c+1):
            j = radius-r
            out.extend((L(w,j-1),C(w,j),-C(w-radius+t,j),1))
        return out
    @lru_cache(2048)
    def N(p,q):
        A = weights(p+2*k-1-c,k,se)
        B = weights(q+2*l-1-c,l,sf)
        return sum(m*A[i]*B[j] for i,j,m in terms)
    return N

# Independent literal trace sum: exhaust all labelled placements on small C.
def trace_vector(c,w,k,x,e):
    return [L(w,k-r.bit_count()-1)
            + int(bool(x&r))*(C(w,k-r.bit_count())
                              - int(not(r&e))*C(w-k+e.bit_count(),k-r.bit_count()))
            + int(r==e) for r in range(1<<c)]

checks = 0
for c in range(1,7):
    for k,l,p,q in ((2,3,3,4),(3,3,2,2),(4,2,5,4)):
        u,v = p+2*k-1-c,q+2*l-1-c
        if min(u,v)<0: continue
        def vectors(w,radius):
            return [trace_vector(c,w,radius,1<<i,E)
                    for i in range(c) for E in range(1<<c)
                    if not E&(1<<i) and 0<=radius-E.bit_count()<=w]
        left,right = vectors(u,k),vectors(v,l)
        top = max(sum(a*b for a,b in zip(A,reversed(B))) for A in left for B in right)
        assert top == evaluator(c,k,l,canonical(c,k,l))(p,q)
        checks += len(left)*len(right)
print("Labelled placement comparisons validating rearrangement:", checks, flush=True)

# For c>=4 put D=k+l-c and s=floor((n-p-q)/2)>D. At most D errors
# are private. With T=p+q: N <= 2^c L(T+2D-2,D), while Vandermonde
# gives (s+1)B >= 2^e binom(T,s) by summing disjoint product choices.
# At the reported cutoff certified forward differences extend the
# inequality, including a 3-set deficit, over every larger integer T.
@lru_cache(None)
def tail(c,D,s,e):
    T = 4
    while True:
        coeff = [(1<<e)*C(T,s-i) - (s+1)*(1<<c)*L(T+2*D-2,D-i)
                 for i in range(s+1)]
        if coeff[0] >= 3*(s+1) and min(coeff)>=0: return T
        T *= 2

limit = 12
stats = Counter()
best = (-10**100,None)
cmax = Counter()
for k in range(2,limit+1):
    for l in range(k,limit+1):
        for c in range(4,k+l+1):
            D = k+l-c
            s,e = divmod(2*(k+l)-2-c,2)
            assert s>D
            T = tail(c,D,s,e)
            cmax[c] = max(cmax[c],T)
            p0,q0 = max(2,c-2*k+1),max(2,c-2*l+1)
            N = evaluator(c,k,l,canonical(c,k,l))
            stats["geometries"] += 1
            def record(p,q):
                global best
                a,b = N(p,q),product_count(p,q,s,e)
                if a-b>best[0]:
                    best = (a-b,(k,l,c,p,q,p+q+2*s+e,a,b))
                if a>=b:
                    print("NONNEGATIVE GAP",k,l,c,p,q,a,b,canonical(c,k,l),flush=True)
            record(p0,q0)
            stack = [(p0,T-1-q0,q0,T-1-p0)]
            while stack:
                a,b,d,f = stack.pop()
                b,f = min(b,T-1-d),min(f,T-1-a)
                if b<a or f<d: continue
                stats["finite rectangle bounds"] += 1
                # Both exact counts are nondecreasing in each parameter.
                if N(b,f)<=product_count(a,d,s,e)-3: continue
                if a==b and d==f:
                    record(a,d)
                    stats["singletons with gap > -3"] += 1
                elif b-a>=f-d:
                    m = (a+b)//2
                    stack.extend(((a,m,d,f),(m+1,b,d,f)))
                else:
                    m = (d+f)//2
                    stack.extend(((a,b,d,m),(a,b,m+1,f)))
print("Arbitrary p,q>=2, 2<=k,l<=12, 4<=c<=k+l:",dict(stats))
print("Largest N-B; witness=(k,l,c,p,q,n,N,B):",best)
print("Largest certified T cutoff per c:",sorted(cmax.items()))
```
