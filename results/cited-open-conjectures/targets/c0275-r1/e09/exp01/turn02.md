```python
from pathlib import Path
import sys, pickle
from collections import Counter
work = Path("/tmp/pappus_flat_audit_mune653x")
sys.path.insert(0, str(work))
import audit as a
N,M,F,strata = a.build()
with (work/"objects.pkl").open("wb") as f:
    pickle.dump((N,M,F,strata), f)

I,g=a.I,a.g
finite=[j for j in M.L if not j&g]
tn=lambda h,k:N.entry("T",h,k)
inv=lambda h,k:N.entry("Tinv",h,k)
bn=lambda h,k:N.entry("beta",h,k)
bm=lambda h,k:M.entry("beta",h,k)
def nz(d): return {s:v for s,v in d.items() if v}
stats=Counter()
largest_parallel=None
for j in finite:
    flats=[k for k in N.L if not j&~k]
    bottom=flats[0]
    assert all(not bottom&~k for k in flats)
    parallel=bottom^j
    if parallel:
        stats["contractions with g parallels"]+=1
    full_positive={p&I for p in M.faces[j] if p&g}
    X={}
    for k in flats:
        below=[h for h in flats if not h&~k]
        topes={p&k for p in full_positive}
        assert 2*len(topes)==M.entry("T",j,k|g)
        at_inf={(k&~h,p&k) for h in flats for p in N.faces[h]}
        strata_count=Counter()
        for p in topes:
            supp=0
            for w,v in at_inf:
                if not ((v^p)&w): supp|=w
            strata_count[k^supp]+=1
        assert nz(strata_count)==nz({h:bm(j,h|g)*tn(h,k) for h in below})
        stats["pointed intervals"]+=1
        stats["positive topes classified"]+=len(topes)
        if parallel:
            stats["pointed intervals with g parallels"]+=1
            if largest_parallel is None or len(topes)>largest_parallel[0]:
                largest_parallel=(len(topes),j,parallel,k,sorted(strata_count.items()))

        x=Counter()
        for h in below:
            b=bm(j,h|g)
            if not b: continue
            for l in below:
                if h!=l and not h&~l:
                    x[l^h]+=b*bn(h,l)*tn(l,k)
        properfinite=[l for l in finite if l!=j and not j&~l and not l&~k]
        for l in properfinite:
            t=M.entry("T",l,k|g)
            assert t%2==0
            x[l^j]-=bm(j,l)*(t//2)
        X[k]=nz(x)

        inverted=Counter()
        for h in below:
            for s,e in X[h].items():
                inverted[s]+=inv(h,k)*e
        target=Counter()
        for h in below[:-1]:
            target[k^h]+=bm(j,h|g)*bn(h,k)
        for l in properfinite:
            target[l^j]-=bm(j,l)*bm(l,k|g)
        assert nz(inverted)==nz(target),(j,k,nz(inverted-target),nz(target-inverted))
        stats["nonzero factor orders compared"]+=len(nz(inverted))
        stats["distinct factor supports before cancellation"]+=len(inverted)
        if j==0 and k==I:
            full=nz(inverted)
print("Whole-lattice audit:",dict(stats))
print("Largest contraction example (topes, contracted mask, g-parallel mask, K, strata):",largest_parallel)
print("Full negative orders (mask, exponent):",sorted((s,e) for s,e in full.items() if e<0))
print("Full positive orders (mask, exponent):",sorted((s,e) for s,e in full.items() if e>0))
q=Counter()
for s,e in full.items():
    q[s.bit_count()]+=e
print("Orders at 1-t^j before common 1-t conversion:",sorted(nz(q).items()))
print("r*bounded and sum of [j]_t orders:",N.r*len([p for p in F if strata[I][p]==I]),sum(v for j,v in q.items() if j>1))
```
