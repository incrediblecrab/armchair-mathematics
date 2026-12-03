```python
from fractions import Fraction as F
from math import comb

# A random DNF with m terms, one per witness pair: require both bits
# of that pair and forbid d=s-2 bits sampled uniformly without
# replacement from the other N=2m-2 bits. Sample terms independently.
# Each individual DNF has sensitivity <=s at every 1-input. All pins
# hold for every DNF, and all its square marginals are consistent.
def certificate(s,m):
    d=s-2; N=2*m-2; den=comb(N,d)
    def C(n,r): return comb(n,r) if 0<=r<=n else 0
    best=F(0); loc=None
    for k in range(2*m+1):  # Hamming weight
        # Condition on F(x)=0. The independent terms remain independent,
        # since the conditioning is a separate failure for each term.
        # A half pair is distance one from satisfying its term iff all
        # blockers miss the k-1 occupied coordinates outside the pair.
        h=F(C(N-(k-1),d),den) if 1<=k<=N+1 else F(0)
        # A full pair must have a blocker hit. Exactly one hit is
        # necessary and sufficient for distance one from its term.
        K=k-2
        if 0<=K<=N:
            fail=den-C(N-K,d)
            t=F(K*C(N-K,d-1),fail) if fail else None
        else: t=None
        lo=max(0,k-m); hi=k//2
        # With b full and a=k-2b half pairs, the expected number
        # of distance-one terms is affine in b.
        if t is None: hi=min(hi,0)
        if lo>hi: continue
        for b in (lo,hi):
            a=k-2*b
            v=a*h+b*(t or 0)
            if v>best: best=v; loc=(a,b)
    # Condition also on the color of ONE specified neighbor, direction i.
    # Given F(x)=0, each independent distance-one term has a unique
    # repair direction (or no repair). F(x^i)=0 forbids repair i for
    # every term, which can only DECREASE its probability of having a
    # repair at all. For F(x^i)=1 expose the first term repairing i;
    # earlier terms are conditioned not to repair i, later ones are free.
    # The exposed term contributes at most 1 extra sensitive direction.
    # Thus 1+best <= s certifies all conditioned square-LP budgets.
    return best,loc

for s in range(6,33):
    v,loc=certificate(s,s*s+1)
    print("s,m",s,s*s+1,"full-square feasible" if v+1<=s else "no certificate",
          "max distance-one expectation",round(float(v),5),"at",loc,
          "exact margin" if s in (15,20) else "",
          str(s-1-v) if s in (15,20) else "",flush=True)

for s in (20,40,80):
    lo=s*(s-2)//2; hi=2*s*s
    assert certificate(s,lo)[0]+1<=s and certificate(s,hi)[0]+1>s
    while hi-lo>1:
        m=(lo+hi)//2
        if certificate(s,m)[0]+1<=s: lo=m
        else: hi=m
    print("feasible full-square endpoint",s,lo,"ratio",round(lo/s**2,5),flush=True)
```
