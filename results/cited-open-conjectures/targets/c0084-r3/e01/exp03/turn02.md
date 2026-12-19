```python
from itertools import combinations, product
from collections import Counter

def run():
    totals = Counter()
    by_s = {}
    increases = Counter()
    free_dims = Counter()
    examples = []
    for s in range(4, 9):
        # Even magnitudes label supp(A) union supp(U); odd magnitudes
        # represent the s+1 gaps, whose multiplicities g_i are arbitrary.
        n = 2*s+1
        bar = lambda v: 2*n+1-v
        supp = tuple(range(2, n, 2))
        gaps = tuple(range(1, n+1, 2))
        le = lambda v,u: all(a<=b for a,b in zip(v,u))
        def D(v,u):
            assert le(v,u)
            used = set(min(z,bar(z)) for z in v)
            unused = [r for r in supp if r not in used]
            fixed = 0
            slopes = [0]*len(gaps)
            for j in range(4):
                t = j
                while t<3 and v[t+1]<=u[t]:
                    t += 1
                cutoff = u[t]
                fixed += int(bar(v[j])<=cutoff)
                fixed += sum((r<=cutoff)+(bar(r)<=cutoff) for r in unused)
                for i,r in enumerate(gaps):
                    slopes[i] += (r<=cutoff)+(bar(r)<=cutoff)
            for i,j in combinations(range(4),2):
                moved = tuple(sorted(bar(z) if k in (i,j) else z
                                     for k,z in enumerate(v)))
                fixed += le(moved,u)
            return (fixed,*slopes)
        cnt = Counter()
        for B in combinations(supp,4):
            p,h,a,b = B
            A,C = (p,a,b,bar(h)), (p,b,bar(a),bar(h))
            for E in combinations(supp,4):
                if len(set(B+E))!=s:
                    continue
                for signs in product(range(2),repeat=4):
                    U = tuple(sorted(bar(r) if neg else r for r,neg in zip(E,signs)))
                    if not le(C,U):
                        continue
                    d = D(U,U)
                    qA,qC = (tuple(i-j for i,j in zip(D(v,U),d)) for v in (A,C))
                    assert min(qA+qC)>=0
                    cnt["order_templates"] += 1
                    coeff = tuple(c-a for a,c in zip(qA,qC))
                    increases["positive_constant"] += coeff[0]>0
                    increases["some_positive_slope"] += max(coeff[1:])>0
                    increases["coefficientwise_nonincreasing"] += max(coeff)<=0
                    if qA[0]:
                        continue
                    cnt["templates_admitting_zero_A"] += 1
                    free = [i for i in range(s+1) if qA[i+1]==0]
                    free_dims[len(free)] += 1
                    # qA vanishes exactly when all gaps outside free are empty.
                    # Test the constant and every unrestricted qC coefficient.
                    if qC[0] or any(qC[i+1] for i in free):
                        cnt["templates_admitting_positive_hidden_C"] += 1
                        if len(examples)<4:
                            examples.append((s,B,U,qA,qC))
                    cnt["zero_A_occupancy_patterns"] += 2**len(free)
        by_s[s] = dict(cnt)
        totals.update(cnt)
    print("counts by union-support size:",by_s)
    print("totals:",dict(totals))
    print("number of freely variable gaps per zero-A template:",dict(sorted(free_dims.items())))
    print("qC-qA coefficient signs over all order templates:",dict(increases))
    print("positive hidden templates (first four, even-labeled):",examples)
run()
```
