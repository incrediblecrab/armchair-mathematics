```python
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
from time import monotonic

# First exhaustive stratum: the 14 unmarked residual singletons occupy
# exactly seven projective directions after projection from the two marks.
# There cannot be fewer: over {p,-p} a cap permits at most two points.
# If both signs occur their tags must be opposite (use the two marks);
# if only one sign occurs there are at most two tags on that vertical line.
# Thus every direction here is saturated, even for the additional pairs.
#
# It suffices in this stratum to use a rank-six projection. For directions
# p_i let c_i be the total signed multiplicity. If c != 0 retain the single
# relation c, otherwise retain any one nonzero relation. F_3^7/<relation>
# maps onto the old projection; retaining the old tags gives a zero-total
# lift, and every zero upstairs maps to a zero downstairs. Distinct
# projective directions imply relation support h >= 3.
#
# Orient the directions on the unique circuit so its relation is
# p_1+...+p_h=0. The total coefficients are q there and zero elsewhere.
# Reversing all circuit orientations permits q=0,1. A shear kills all
# midpoint tags except the circuit sum t. Local types (s,a,b):
# s=0: (+p,-p) with offsets (0,0) from their signed midpoint tags;
# s=+/-1: (s*p,s*p) with offsets (+1,-1).
# The two multiplicities are 1+2a,1+2b. Off-circuit choose s>=0.
def local_types(on, q):
    out = []
    for s in ((-1,0,1) if on else (0,1)):
        for a in range(8):
            for b in range(8-a):
                c = 2*(a-b) if s == 0 else s*(2+2*(a+b))
                if c % 3 == q and not (not on and s == 0 and a>b):
                    out.append((s,a,b))
    return sorted(out, key=lambda x:(x[1]+x[2],x))

@lru_cache(None)
def profiles(on,q,n):
    types = local_types(on,q)
    groups = [[] for _ in range(8)]
    def visit(pre, start, used):
        if len(pre)==n:
            groups[used].append(pre)
            return
        for i in range(start,len(types)):
            x=types[i]
            w=x[1]+x[2]
            if used+w*(n-len(pre))>7:
                break
            visit(pre+(x,),i,used+w)
    visit((),0,0)
    return groups

@lru_cache(None)
def circuit_cap(ss,t):
    if len(ss)!=3:
        return True
    for b in (1,-1):
        poss={0}
        for s in ss:
            offsets = (0,) if s==0 else ((1,-1) if s==b else ())
            poss={(i+j)%3 for i in poss for j in offsets}
        if (-b*t)%3 in poss:
            return False
    return True

# An integer encodes a length polynomial in base 2^32. No coefficient
# carries: even before truncating, at most 2^30 indexed subsets exist.
unit=(1,0,0)
mask=(1<<(32*16))-1
def mul(A,B):
    a,b,c=A
    d,e,f=B
    return ((a*d+b*f+c*e)&mask,(a*e+b*d+c*f)&mask,(a*f+b*e+c*d)&mask)

@lru_cache(None)
def local(x,u):
    s,a,b=x
    A,B=1+2*a,1+2*b
    z=[0,0,0]
    for i in range(A+1):
        for j in range(min(B,15-i)+1):
            c=i-j if s==0 else s*(i+j)
            if (c-u)%3==0:
                tag=(0 if s==0 else i-j)%3
                z[tag]+=(comb(A,i)*comb(B,j))<<(32*(i+j))
    return tuple(z)

@lru_cache(120000)
def product(xs,u):
    return mul(product(xs[:-1],u),local(xs[-1],u)) if xs else unit

@lru_cache(None)
def vertical(a,b):
    # The marks themselves have been deleted, leaving their additional pairs.
    z=[0,0,0]
    for i in range(2*a+1):
        for j in range(2*b+1):
            z[(i-j)%3]+=(comb(2*a,i)*comb(2*b,j))<<(32*(i+j))
    return tuple(z)

def layer(x,k):
    return (x>>(32*k))&0xffffffff

def independent_check(h,I,O,m,n,t):
    # Construct actual seven-coordinate points and count indexed 15-zeros
    # directly after deleting one + mark. No circuit factorization here.
    import numpy as np
    axes=np.eye(6,dtype=int)
    ps=list(axes[:h-1])
    ps.append(-sum(ps))
    ps.extend(axes[h-1:])
    E=(0,)*6+(1,)
    pts=[E]*(2*m)+[(0,)*6+(2,)]*(1+2*n)
    for k,((s,a,b),p) in enumerate(zip(I+O,ps)):
        tag=t if k==0 else 0
        for d,j,w in ((1 if s==0 else s,0 if s==0 else 1,1+2*a),
                      (-1 if s==0 else s,0 if s==0 else -1,1+2*b)):
            g=tuple(int(v)%3 for v in d*p)+((d*tag+j)%3,)
            pts.extend([g]*w)
    assert len(pts)==29
    F=np.zeros((16,)+(3,)*7,dtype=np.int64)
    F[(0,)*8]=1
    for g in pts:
        F[1:]+=np.roll(F[:-1],g,axis=tuple(range(1,8)))
    return int(F[(15,)+(0,)*7])

start=monotonic()
for h in range(3,8):
    stats=Counter()
    best=None
    for q in (0,1):
        for i,Is in enumerate(profiles(True,q,h)):
            for o,Os in enumerate(profiles(False,0,7-h)):
                if i+o>7 or not Is or not Os:
                    continue
                for I in Is:
                    inside=tuple(product(I,u) for u in range(3))
                    ss=tuple(s for s,a,b in I)
                    for O in Os:
                        outside=product(O,0)
                        off=sum(2*(a-b) for s,a,b in I+O if s)
                        for m in range(8-i-o):
                            n=7-i-o-m
                            base=mul(outside,vertical(m,n))
                            for t in range(3):
                                if (q*t+off+2*(m-n))%3 or not circuit_cap(ss,t):
                                    continue
                                stats[q]+=1
                                # B has total zero. On deleting the + mark,
                                # N15 = N13^0(B) + N14^(+e7)(B).
                                n13=n14=0
                                for u in range(3):
                                    f=mul(base,inside[u])
                                    n13+=layer(f[(-u*t)%3],13)
                                    n14+=layer(f[(1-u*t)%3],14)
                                N=n13+n14
                                if best is None or N<best[0]:
                                    best=(N,I,O,m,n,t,n13,n14)
    if best is not None:
        N,I,O,m,n,t,n13,n14=best
        assert independent_check(h,I,O,m,n,t)==N
    print("circuit",h,"zero-total cap profiles by q",dict(stats),
          "minimum and rebuilder (N,I,O,m,n,t,N13,N14)",best,
          "seconds",round(monotonic()-start,1),flush=True)
```
