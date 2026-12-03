```python
from math import isqrt
from functools import lru_cache
from collections import Counter, defaultdict

S = 1 << 14
def ceildiv(a,b): return -(-a//b)
def sqrtup(a): return isqrt(a-1)+1
@lru_cache(None)
def phi(e): return 2*S + sqrtup((e*e+4)*S*S)
@lru_cache(None)
def upper(b,e):
    M=phi(e)
    # Upper root of (z-b)(z-M)=e+1, in units of S, then sqrt.
    z=ceildiv(b*S+M+sqrtup((b*S-M)**2+4*(e+1)*S*S),2)
    return sqrtup(z*S)
@lru_cache(None)
def p(u,j):
    if j==0: return 1
    if j==1: return u
    return u*p(u,j-1)-S*S*p(u,j-2)
@lru_cache(None)
def benchmark(h):
    return max((k-1)**(2*h-2*k-1) for k in range(3,h))
@lru_cache(None)
def rejects(h,c,u,D,an,ad):
    # Hypothesis g<=c/sqrt(B) implies R <= u/S + 1/1024.
    B=benchmark(h)
    assert B>(1024*c)**2 and u>=2*S
    num=2*an*S**(2*D+1)
    den=ad*(u+S//1024)*p(u,D)**2
    return num*num*B > c*c*den*den
@lru_cache(None)
def hub_reject(h,c,b,e,u,lower):
    v=max(b*S,lower*lower//S)-phi(e)
    return v>0 and rejects(h,c,u,h-b-e,v*v,2*v*v+2*(e+1)*S*S)
@lru_cache(None)
def apex_reject(h,c,U,L,t,f,b,e):
    # Split the allowed radii into bins, and use only outward bounds.
    # This vertex w is a Perron maximum, not necessarily the original hub.
    # From any attachment to w the transfer distance is at most L=ecc(w).
    lo=max(2*S,isqrt(max(t,b)*S*S))
    if U<lo: return True
    step=S//16
    while lo<=U:
        u=min(U,(lo//step+1)*step)
        # Lemma 6.3 at the lower end of the bin.
        an=lo*(lo-S)
        ad=2*S*((h-1)*S-lo)
        if not (rejects(h,c,u,L,an,ad) or
                hub_reject(h,c,t,f,u,lo) or hub_reject(h,c,b,e,u,lo)):
            return False
        lo=u+1 if u==U else u
    return True

for c in (1,3,5):
    final=defaultdict(set)
    origins=defaultdict(set)
    for h in range(15,100):
        # If r<=2, transfer from the maximum using p_{h-1}(2)=h.
        assert rejects(h,c,2*S,h-1,1,h)
        for e in (1,2,3):
            for b in range(1,h-e-1):
                D=h-b-e
                U=max(2*S,upper(b,e))
                # Diameter <= D+e+1: after removing the e extras the
                # broom has diameter <=D+1, and each extension adds <=1.
                delta=min(2*D,h-b+1,D+e+1)
                U=min(U,sqrtup(phi(max(0,h-D-1))*S))
                if (rejects(h,c,U,delta-1,1,h)
                    or hub_reject(h,c,b,e,U,2*S)): continue
                # r>2 forces degree t>=3 at every Perron maximum.
                # If w is the original hub its parameters are already known.
                # Otherwise its base degree was <=2 and e vertices were added.
                cases={(b,D)} if b>=3 else set()
                cases.update((t,L) for t in range(3,e+3)
                              for L in range((D+1)//2,min(delta-1,h-t)+1))
                for t,L in cases:
                    f=h-t-L
                    if f<=0: continue  # f=0 is an unrooted broom, treated separately
                    # At a maximum r<=t; squaring its equation gives
                    # r^2<=t+s, with at most f+1 distance-two vertices.
                    # Extending the w-to-farthest path at w gives L+2 vertices.
                    u=min(U,t*S,upper(t,f),sqrtup((t+f+1)*S*S),
                          sqrtup(phi(h-L-2)*S))
                    if u<=2*S or apex_reject(h,c,u,L,t,f,b,e): continue
                    final[h].add((t,f))
                    origins[h].add((b,e))
    print("multiple of comet bound",c,
          "surviving original groups",sum(map(len,origins.values())),
          "surviving apex groups",sum(map(len,final.values())),
          "apex excesses",sorted(Counter(f for V in final.values() for _,f in V).items()))
    for h,V in sorted(final.items()):
        print(h,sorted(V))
```
