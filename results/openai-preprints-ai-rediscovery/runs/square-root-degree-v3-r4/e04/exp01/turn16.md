```python
# Test a continuous-bias barrier for ALL quadratic gates, with independent
# degree weights. Use dyadic knots accumulating at both endpoints instead
# of interpolating linearly down to zero. A linear tail fails on NAE3 at a
# sensitive vertex; a p^alpha-like tail can handle both NAE3 and AND2.
#
# Passing at the input knots implies passing throughout their convex hull:
# round each p_i independently to neighboring knots. Multiaffinity, the
# independence of partial_i q from p_i, and concavity of v give the result
# by Jensen, for each fixed weight vector. Check q itself, not its rounding.
from functools import lru_cache
from fractions import Fraction as F
from itertools import permutations, product
from collections import Counter

def classes():
    n=4
    rem=set()
    for m in range(65536):
        f=[(m>>x)&1 for x in range(16)]
        for i in range(4):
            for x in range(16):
                if x>>i&1: f[x]-=f[x^(1<<i)]
        if all(not f[s] or s.bit_count()<=2 for s in range(16)):
            rem.add(m)
    reps=[]
    while rem:
        m=min(rem)
        for perm in permutations(range(4)):
            idx=[sum(((x>>i)&1)<<perm[i] for i in range(4)) for x in range(16)]
            for z in range(16):
                h=sum(((m>>(x^z))&1)<<j for j,x in enumerate(idx))
                rem.discard(h); rem.discard(h^65535)
        axes=[i for i in range(4) if any(((m>>x)^(m>>(x^(1<<i))))&1 for x in range(16))]
        n=len(axes)
        f=[(m>>sum(((x>>j)&1)<<i for j,i in enumerate(axes)))&1 for x in range(1<<n)]
        for i in range(n):
            for x in range(1<<n):
                if x>>i&1: f[x]-=f[x^(1<<i)]
        E=[(i,j,f[(1<<i)|(1<<j)]) for i in range(n) for j in range(i) if f[(1<<i)|(1<<j)]]
        if E: reps.append((m,n,f[0],[f[1<<i] for i in range(n)],E))
    return reps

G=classes()
print("quadratic cores (four-bit NPN mask, essential arity, quadratic edges):",
      [(hex(m),n,E) for m,n,c,b,E in G],flush=True)

# For K_{s,t} support, the squared optimal weighted slope is the sum of
# the squared part totals. For K3, order a>=b>=c. Either all sqrt-weights
# are <=1/sqrt(2), or only the largest exceeds it, with the other two at
# most sqrt(1-r^2). The exact squared optimum is (a+b+c)^2/2 if a<=b+c
# and a^2+(b+c)^2 otherwise.
def check(L,start,num,den):
    D=1<<L
    # q and every cofactor derivative have denominators D² and D
    # respectively. v(2^-k) has a common scale den^(2L) for k<=2L.
    scale=den**(2*L)
    vs=[0]+[z*scale for z in start]
    for k in range(len(vs),2*L+1):
        assert vs[-1]*num%den==0
        vs.append(vs[-1]*num//den)
    # v at 0 is 0, with the same geometric tail continued indefinitely.
    slopes=[(vs[k]-vs[k+1])*(1<<(k+1)) for k in range(1,2*L)]
    assert min(slopes)>0 and all(a<=b for a,b in zip(slopes,slopes[1:]))
    assert 2*num>den and num<den
    A=sorted({a for k in range(1,L+1) for a in [D>>k,D-(D>>k)]})
    pv={a:vs[L-((min(a,D-a)).bit_length()-1)] for a in A}
    @lru_cache(None)
    def out(q):
        # Return exact v(q/D²) times scale*D².
        q=min(q,D*D-q)
        if q==0: return 0
        h=1<<(q.bit_length()-1)
        k=2*L-(h.bit_length()-1)
        if q==h: return vs[k]*D*D
        return (vs[k]*(2*h-q)+vs[k-1]*(q-h))*(D*D//h)
    for m,n,c,b,E in G:
        edges={frozenset((i,j)) for i,j,z in E}
        triangle=n==3 and len(E)==3
        if not triangle:
            U={i for i in range(n) if frozenset((0,i)) not in edges}
            V=set(range(n))-U
            assert edges=={frozenset((i,j)) for i in U for j in V}
        fails=0; bestN=-1; bestD=1; ex=None
        for p in product(A,repeat=n):
            q=c*D*D+sum(x*y for x,y in zip(b,p))*D
            d=[x*D for x in b]
            for i,j,z in E:
                q+=z*p[i]*p[j]
                d[i]+=z*p[j]; d[j]+=z*p[i]
            assert 0<q<D*D
            a=[abs(z)*pv[t]*D for t,z in zip(p,d)]
            y=out(q)
            if triangle:
                h=max(a); t=sum(a)-h
                N,B=(h*h+t*t,y*y) if h>=t else ((h+t)**2,2*y*y)
            else:
                N,B=sum(a[i] for i in U)**2+sum(a[i] for i in V)**2,y*y
            fails+=N>B
            if N*bestD>bestN*B: bestN,bestD,ex=N,B,(p,q)
        rat=F(bestN,bestD)
        print("L",L,"mask",hex(m),"assignments",len(A)**n,"exact failures",fails,
              "max squared ratio",rat,"at",tuple(F(x,D) for x in ex[0]),
              "output",F(ex[1],D*D),flush=True)

check(12,(100,80,52,32),3,5)
```
