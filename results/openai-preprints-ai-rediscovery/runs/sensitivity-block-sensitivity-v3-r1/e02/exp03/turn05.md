```python
from math import comb, log
from fractions import Fraction

# Certificates for a *composable* relaxation. Use the independent random
# pair DNF from turn 4. Condition at x on the complete restriction of F
# to a q-face through x. For q=1 expose the first term repairing the
# specified direction, subtracting its own unconditioned contribution.
#
# For larger q, expose EACH term's restriction to the face. The terms
# remain independent. A term nonzero anywhere on the face cannot repair
# an outside direction at a zero of F on the face: all its outside
# literals are already satisfied. A term identically zero on the face
# has at least one failed outside literal. Ignore the q inside directions
# and the <=q pairs meeting the face axes (at most one repair per term).
# For untouched pairs use k = number of occupied OUTSIDE bits. Counts
# a,b of untouched half/full pairs satisfy a+2*b <= k. Thus their total
# expected repairs are bounded by max(k*h, (k/2)*t), including when
# other outside bits belong to touched pairs. Bound is uniform over the
# exposed restrictions, hence also over any conditioning on face colors.
def cert(s,m,q,detail=False):
    d=s-2
    N=2*m-2
    D=comb(N,d)
    def C(n,j): return comb(n,j) if 0<=j<=n else 0
    worst=Fraction(0); at=None
    for k in range(2*m+1):
        H=C(N-k+1,d) if 1<=k<=N+1 else 0
        K=k-2
        fail=D-C(N-K,d) if 0<=K<=N else 0
        T=K*C(N-K,d-1) if fail else 0
        U=fail or 1
        # Each candidate has value offset + (ah*H/D + bt*T/U)/den.
        candidates=[]
        if q==1:
            lo=max(0,k-m)
            hi=k//2 if fail else 0
            for ahit,bhit in [(0,0),(1,0),(0,1)]:
                if (ahit and not H) or (bhit and not T): continue
                L=max(lo,bhit); R=min(hi,(k-ahit)//2)
                if L<=R:
                    for b in {L,R}:
                        candidates.append((ahit+bhit,k-2*b-ahit,b-bhit,1))
        else:
            candidates=[(2*q,k,0,1),(2*q,0,k,2)]
        for off,ah,bt,den in candidates:
            bot=den*D*U
            top=off*bot+ah*H*U+bt*T*D
            if not detail:
                if top>s*bot: return False
            elif top*worst.denominator>worst.numerator*bot:
                worst=Fraction(top,bot); at=(k,off,ah,bt,den)
    return (worst,at) if detail else True

# All comparisons, including in the searches, are integer comparisons.
# Report concrete certified seeds; the endpoints need not be optimal LPs.
best=(0,None)
for s in (8,9,10,12,16,24,32,40,48,64):
    lo=s; hi=2*s*s
    assert cert(s,lo,1) and not cert(s,hi,1)
    while hi-lo>1:
        m=(lo+hi)//2
        if cert(s,m,1): lo=m
        else: hi=m
    v,at=cert(s,lo,1,True)
    assert v<=s
    exponent=log(lo)/log(s)
    best=max(best,(exponent,(s,lo)))
    print("q=1 seed",s,lo,"max certificate cost",float(v),"at",at,
          "composition exponent",round(exponent,6),flush=True)
print("best sampled square exponent",best)
for q,s in [(2,40),(4,80),(8,160)]:
    m=9*s*s//8
    print("full q-face conditioning",q,"s,m",s,m,"certified",cert(s,m,q),flush=True)

# Reason to amplify: substitute independent inner random functions into
# an independent outer random function. Expose all inner restrictions to
# the projected q-face. At most q outer coordinates vary. The observed
# composite colors condition the outer function only on a <=q-face.
# The expected composite sensitive degree conditional on all these data
# is the expected sum over outer-sensitive rows of inner sensitive degrees;
# by independence this is <= s_inner*s_outer. The deterministic pins
# compose too (witnesses are rectangles), and symmetrizing recovers the
# requested orbit marginals. Thus *any* certified m>s^2 gives unbounded
# m^j/(s^j)^2 in the relaxation, not an actual counterexample to P.
```
