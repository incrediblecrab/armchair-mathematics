```python
from runpy import run_path
from time import monotonic

g = run_path("/tmp/affA2_presburger__mg9hltu.py")
globals().update({k: v for k, v in g.items() if not k.startswith("__")})
meet = bind("map_intersect", ptr, ptr, ptr)
equal = bind("map_is_equal", C.c_int, ptr, ptr)

def check_equal(label, m, n):
    result = equal(m.p, n.p)
    if result < 0:
        raise RuntimeError(err(ctx))
    if not result:
        for side, delta in (("encoded only", m-n), ("reference only", n-m)):
            if not delta.is_empty():
                raise AssertionError((label, side, delta.witness()))

# Independent order predicate: violation at prefix p means that one
# adjusted entry falls strictly outside the top's three adjusted entries.
universe = mk(["0 = 0"])
ref_order = {}
for r, s in product(residues, repeat=2):
    W, X = window(G,r), window(H,s)
    violations = []
    for last in range(3):
        V = [w-3*int(j>last) for j,w in enumerate(W)]
        for i,x in enumerate(X):
            v = x-3*int(i>last)
            for sign in (-1,1):
                violations.append("("+" and ".join(ge(sign*(v-w)-1) for w in V)+")")
    outside = mk(["("+" or ".join(violations)+")"])
    order = (universe-outside).simplify()
    check_equal(("rank",r,s),down(r,s),order)
    ref_order[r,s] = order
print("All 36 symbolic Bruhat maps agree with the prefix-rank extrema, unbounded.",flush=True)

# Compare the sign-of-k orientation with actual strict Bruhat order.
# Swapping two distinct residues already excludes equality of the windows.
nm = 0
for s, (i,j), d in product(residues,pairs,sorted({c.dw for c in allcharts})):
    r = list(s)
    r[i],r[j] = r[j],r[i]
    r = tuple(r)
    W, X = window(G,r),window(H,s)
    c = 3-i-j
    restriction = [eq(G[c]-H[c])]
    for t,(dx,dy) in enumerate(zip(ds(X),ds(W))):
        if d & (1<<t):
            restriction.append("("+ge(-dx)+" or "+ge(dy-1)+")")
    ref = M(meet(ref_order[r,s].cp(),mk(restriction).cp()))
    check_equal(("upward eligible reflection",s,i,j,d),near(s,i,j,d),ref)
    nm += 1
print(nm,"symbolic neighbor maps agree with strict Bruhat order and descent retention.",flush=True)

# Independent positive-degree predicate: pack n_j consecutive integer
# reflection parameters into each pair's allowed segment. A run fits iff
# its endpoints fit. Empty segments must allow n_j=0 without any endpoint.
clock = monotonic()
npred = ndesc = 0
for ci,ch in enumerate(allcharts):
    for t,delta in enumerate(ds(window(G,ch.r))):
        wrong = ge(-delta) if ch.dw & (1<<t) else ge(delta-1)
        assert mk(ch.top+[wrong]).is_empty(), ("top descent",ch.key,t)
        ndesc += 1
    for s in residues:
        rules = [f"n0+n1+n2 > ({ch.ell.text()})"]
        for m,(i,j) in enumerate(pairs):
            k,n = f"k{m}",f"n{m}"
            A,B = f"({H[j].text()})+{k}",f"({H[i].text()})-{k}"
            endpoints = [
                f"({ch.lo[i,s[j]].text()}) <= {A}",
                f"{A}+{n}-1 <= ({ch.hi[i,s[j]].text()})",
                f"({ch.lo[j,s[i]].text()}) <= {B}-{n}+1",
                f"{B} <= ({ch.hi[j,s[i]].text()})",
            ]
            rules += [f"{n} >= 0",f"({n} = 0 or ("+" and ".join(endpoints)+"))"]
        packed = mk(["exists (n0,n1,n2,k0,k1,k2 : "+" and ".join(rules)+")"])
        ref = M(meet(ch.interval(s).cp(),packed.cp()))
        check_equal(("positive full degree",ch.key,s),ch.interval(s,True),ref)
        npred += 1
    if (ci+1)%36 == 0:
        print("Audited",ci+1,"top charts in",round(monotonic()-clock,2),"seconds.",flush=True)
print("All",npred,"symbolic positivity predicates agree with integer reflection packing;",
      ndesc,"top-descent checks passed. No length bound.",flush=True)
```
