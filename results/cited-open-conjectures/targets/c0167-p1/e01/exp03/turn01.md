```python
from math import isqrt
from collections import Counter

S = 1 << 84
S2 = S*S
stats, records = Counter(), {}
uncertain = []

def test(family, v, d, p, r, a, b):
    x, y = p*v, r*v
    A, B, C, D = a-1+x, a+r*d, b+p*d, b-1+y
    edges = (a*(a-1)//2, a*x, x*r*d, b*y, b*(b-1)//2)
    products = (A*A, A*B, B*C, C*D, D*D)
    # Each summand times S lies in [floor, floor+1).
    Rlo = sum(isqrt((m*S)**2 // z) for m,z in zip(edges, products))
    Rhi = Rlo+5
    k = p*r
    if family == "binary":
        slo = isqrt(k*(d//2)*S2)
    else:
        slo = (isqrt(k*S2) + isqrt(k*v*S2))//2
    shi = slo+2

    u, w = (a-1)*S, (b-1)*S
    e, f, g = a*x*S2, k*d*d*S2, b*y*S2
    def sturm(t, detail=False):
        # Leading principal minors of tI-SQ. Sign changes count roots above t/S.
        P1 = t-u
        P2 = t*P1-e
        P3 = t*P2-f*P1
        P4 = (t-w)*P3-g*P2
        seq = (1,P1,P2,P3,P4)
        signs = [z > 0 for z in seq if z]
        count = sum(i != j for i,j in zip(signs, signs[1:]))
        return (count,seq) if detail else count

    key = (family, "equal clones" if p == r else "unequal clones")
    pars = (v,d,p,r,a,b)
    stats[key,"tested"] += 1
    if slo > Rhi-S or sturm(Rhi-S) >= 2:
        print("EXACT VIOLATION", key, "(v,d,p,r,a,b)", pars,
              "degrees", (A,B,C,D), "edge counts", edges,
              "S,Rlo,Rhi,slo,shi", (S,Rlo,Rhi,slo,shi),
              "Sturm at (Rhi-S)/S", sturm(Rhi-S,True), flush=True)
        raise SystemExit
    if shi > Rlo-S or sturm(Rlo-S) >= 2:
        stats[key,"unresolved"] += 1
        if len(uncertain) < 5:
            uncertain.append((key,pars))
    if sturm(slo) < 2:
        stats[key,"nonconstant attains lambda2"] += 1

    def record(label, lower, upper):
        old = records.get((key,label))
        if old is None:
            records[key,label] = (lower, upper, pars)
        else:
            records[key,label] = (min(lower,old[0]), min(upper,old[1]),
                                  pars if upper < old[1] else old[2])

    record("R-1-sqrt(pr)*sigma", Rlo-S-shi, Rhi-S-slo)
    label = "R-1-lambda2"
    old = records.get((key,label))
    if old is not None:
        t = Rlo-S-old[1]
        if shi <= t and sturm(t) < 2:
            return
    lo, hi = -max(A,B,C,D)*S-1, max(A,B,C,D)*S+1
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sturm(mid) >= 2:
            lo = mid
        else:
            hi = mid
    record(label, Rlo-S-max(hi,shi), Rhi-S-max(lo,slo))

connectors = (
    [("binary", 2**h-1, 2**(h-1)) for h in (2,3,4,6,9,16)] +
    [("Paley", v, (v-1)//2) for v in (5,13,17,29,97,257,65537)]
)
for family,v,d in connectors:
    if v <= 29:
        for p in range(1,7):
            for r in range(p,7):
                for a in range(1,25):
                    for b in range(a if p == r else 1,25):
                        test(family,v,d,p,r,a,b)

    clones = (1,2,3,7,32,256,65536,10**8)
    for i,p in enumerate(clones):
        for r in clones[i:]:
            targets = {c*10**j for j in range(13) for c in (1,3)}
            for z in (p*v,r*v,isqrt(p*r*v*v)):
                targets.update(max(1,z*c//q) for c,q in
                               ((1,16),(1,4),(1,1),(4,1),(16,1)))
            cases = set()
            for L in targets:
                # A detached half has Perron root L exactly at core size L(L+1)/(L+ports).
                a0 = L*(L+1)//(L+p*v)
                b0 = L*(L+1)//(L+r*v)
                for da in (-1,0,1,2):
                    for db in (-1,0,1,2):
                        a,b = max(1,a0+da), max(1,b0+db)
                        cases.add((min(a,b),max(a,b)) if p == r else (a,b))
            for a,b in sorted(cases):
                test(family,v,d,p,r,a,b)

print("Scale S =", S, "; all reported margin interval endpoints are integers divided by S.")
for key in sorted({i[0] for i in stats}):
    print(key, {k:stats[key,k] for k in ("tested","unresolved","nonconstant attains lambda2")})
    for label in ("R-1-lambda2","R-1-sqrt(pr)*sigma"):
        print(" ",label,"minimum enclosure and upper-end witness (v,d,p,r,a,b):",
              records[key,label])
print("Unresolved examples:", uncertain)
```
