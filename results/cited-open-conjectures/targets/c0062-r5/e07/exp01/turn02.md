```python
from pathlib import Path
from itertools import product
from collections import Counter
import hashlib, json, runpy
from time import monotonic

work = Path("macdonald_gap2_6rffd9w3")
E = runpy.run_path(str(work / "engine.py"))
records, negatives = [], []
for r, alphabet in [(5, (0, 1, 2)), (6, (0, 2))]:
    for k in (5, 7, 11):
        start = monotonic()
        hist = Counter()
        positive = internal_zeros = wrong_degree = negative_count = 0
        tops, sizes = [], []
        for g in product(alphabet, repeat=r-1):
            a = E["shape"](g)
            b = E["top"](a)
            p, nodes = E["solve"](a, k)
            p = list(map(int, p))
            nz = [d for d, c in enumerate(p) if c]
            assert nz, (a, b, k, "identically zero")
            lo, hi = nz[0], nz[-1]
            neg = [(d, p[d]) for d in nz if p[d] < 0]
            if neg:
                negatives.append((a, b, k, neg[0]))
            negative_count += len(neg)
            positive += len(nz) - len(neg)
            internal_zeros += hi-lo+1-len(nz)
            D = k*sum(i*x for i,x in enumerate(a)) + sum(x*(x-1)//2 for x in b)
            wrong_degree += hi != D
            hist[(lo,p[lo],p[hi])] += 1
            tops.append(hi)
            sizes.append(sum(a))
            digest = hashlib.sha256(",".join(map(str,p)).encode("ascii")).hexdigest()
            records.append(dict(g=g,k=k,sha256=digest,lo=lo,hi=hi))
            if g == (2,)*(r-1) and k == 11:
                mid = (lo+hi)//2
                print("EXTREME", dict(a=a,b=b,k=k,n=sum(a),nodes=nodes,
                                      low=(lo,p[lo:lo+5]),high=(hi,p[-5:]),
                                      mid=(mid,p[mid]),at_one=sum(p),sha256=digest), flush=True)
        print("GROUP", dict(r=r,k=k,cases=len(tops),sizes=(min(sizes),max(sizes)),
                            degrees=(min(tops),max(tops)),positive=positive,
                            negative=negative_count,internal_zeros=internal_zeros,
                            wrong_degree=wrong_degree,edge_hist=dict(hist),
                            seconds=round(monotonic()-start,2)), flush=True)
(work / "checksums.json").write_text(json.dumps(records))
print("RESULT",len(records),"polynomials; first negative per failing case:",negatives,flush=True)
```
