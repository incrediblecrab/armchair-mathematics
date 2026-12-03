```python
from collections import Counter
from fractions import Fraction
from math import gcd
import time

# Exhaust ALL point-transitive nine-point antichains, without assuming
# that the stabilizer of an exceptional S is transitive on its complement.
# A Sylow 3-subgroup of any transitive group of degree 9 is transitive:
# choose it to contain a Sylow subgroup of a point stabilizer and use
# orbit-stabilizer. If it contains an element of order 9, that is a
# 9-cycle. Otherwise choose a nonidentity central element z of order 3.
# Its three orbits all have size 3. Some element g cycles the three
# orbits; <g,z> is then regular elementary abelian of order 9.
# Thus just TWO regular actions suffice, up to relabeling.
start = time.monotonic()
U = 511
weights = (252,224,189,144,84)
def subs(x):
    y = x
    while True:
        yield y
        if not y: break
        y = (y-1)&x

def direct(B):
    bs = set(B)
    assert len(bs)==len(B) and not any(y in bs for x in B for y in subs(x) if y!=x)
    H = [s for s in range(512) if len({s&x for x in B})==1<<s.bit_count()]
    h = [sum(s.bit_count()==k for s in H) for k in range(5)]
    T = [s for s in H if s.bit_count()==4 and s not in bs and (U^s) not in bs]
    D = sum(a*b for a,b in zip(weights,h))-252*len(B)
    return D-42*len(T),D,h,T

def run(kind):
    if kind=="C9":
        perms = [[(j+t)%9 for j in range(9)] for t in range(9)]
    else:
        perms = [[3*((j//3+t//3)%3)+(j%3+t%3)%3 for j in range(9)] for t in range(9)]
    oid = {}
    orbs = []
    for x in range(512):
        if x in oid: continue
        O = tuple(sorted({sum(((x>>j)&1)<<p[j] for j in range(9)) for p in perms}))
        for y in O: oid[y] = len(orbs)
        assert all(y.bit_count()==x.bit_count() for y in O)
        orbs.append(O)
    probes = [O for O in orbs if O[0].bit_count()<=4]
    # One 16-bit lane per probe orbit. A complete lane means all traces
    # occur at the representative, hence at every probe in its orbit.
    pad = 0
    ev = [0]*len(orbs)
    rep = [0]*len(orbs)
    masks = Counter()
    four = Counter()
    for i,PO in enumerate(probes):
        s = PO[0]
        k = s.bit_count()
        ix = {r:j for j,r in enumerate(subs(s))}
        b = 1<<(16*i)
        pad |= (65536-(1<<len(ix))) << (16*i)
        masks[weights[k]*len(PO)] |= b
        if k==4:
            four[len(PO)] |= b
            rep[oid[s]] |= b
            rep[oid[U^s]] |= b
        for j,O in enumerate(orbs):
            ev[j] |= sum(1<<ix[r] for r in {x&s for x in O}) << (16*i)
    compat = [sum(1<<j for j,P in enumerate(orbs) if j>i and
                  all(x&y not in (x,y) for x in O for y in P))
              for i,O in enumerate(orbs)]
    lens = list(map(len,orbs))
    # Rank-four orbits always have size 9 since a stabilizer acts freely
    # on points and its order must divide the probe size.
    assert list(four)==[9]
    four = four[9]
    prices = tuple(masks.items())
    by_size = Counter()
    eligible = Counter()
    best = [None,None]
    ratio = [None,None]
    fixed = [None,None]
    zero_exception = 0
    minimum = 0
    def visit(av,chosen,hit,represented,n):
        nonlocal minimum,zero_exception
        by_size[n] += 1
        z = hit
        for r in (8,4,2,1): z &= z>>r
        D = sum(c*(z&m).bit_count() for c,m in prices)-252*n
        t = 9*(z&four&~represented).bit_count()
        val = D-42*t
        minimum = min(minimum,val)
        if val<0:
            B = sorted(x for i,O in enumerate(orbs) if chosen>>i&1 for x in O)
            v,d,h,T = direct(B)
            assert v==val and d==D and len(T)==t
            print("CREDIT COUNTEREXAMPLE:",kind,B,n,h,t,val,flush=True)
            raise SystemExit
        if t:
            zero_exception += val==0
            missing = (four&~z).bit_count()*9
            eligible[n,bool(missing)] += 1
            for j in range(1+bool(missing)):
                if best[j] is None or val<best[j][0]:
                    best[j] = (val,chosen)
                if ratio[j] is None or D*ratio[j][1]<ratio[j][0]*t:
                    ratio[j] = (D,t,chosen)
        while av:
            b = av&-av
            av ^= b
            j = b.bit_length()-1
            visit(av&compat[j],chosen|b,hit|ev[j],represented|rep[j],n+lens[j])
    visit((1<<len(orbs))-1,0,pad,0,0)
    print("action, Boolean mask orbits, invariant antichains, global min scaled slack:",
          kind,len(orbs),sum(by_size.values()),minimum,flush=True)
    print("t>0 counts: all, with a missing four-trace, equality:",
          sum(eligible.values()),sum(v for (n,m),v in eligible.items() if m),zero_exception,flush=True)
    for j in range(2):
        for label,C in (("minimum slack",best[j]),("minimum 6D9/t",ratio[j])):
            if not C: continue
            chosen = C[-1]
            seeds = [O[0] for i,O in enumerate(orbs) if chosen>>i&1]
            B = sorted(x for i,O in enumerate(orbs) if chosen>>i&1 for x in O)
            val,D,h,T = direct(B)
            assert T and (not j or h[4]<126)
            if label=="minimum slack": assert val==C[0]
            else: assert D==C[0] and len(T)==C[1]
            print(kind,("all exceptional","exceptional and missing")[j],label,
                  "orbit seeds, size, h, t, scaled slack, 6D9/t:",
                  seeds,len(B),h,len(T),val,Fraction(D,42*len(T)),flush=True)
    print("elapsed seconds",round(time.monotonic()-start,1),flush=True)

for group in ("C9","C3xC3"):
    run(group)
```
