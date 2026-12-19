```python
from pathlib import Path
from importlib.util import spec_from_file_location, module_from_spec
from hashlib import sha256
from time import monotonic

path = Path("three_row_15_ey2j66ya/engine.py")
spec = spec_from_file_location("three_row_engine", path)
E = module_from_spec(spec)
spec.loader.exec_module(E)

def certify(indices):
    targets = list(E.partitions(15, 15))
    assert len(targets) == len(set(targets)) == 176
    total = [0]*7
    gap_failures = []
    digest = sha256()
    start = monotonic()
    for count, idx in enumerate(indices, 1):
        mu = targets[idx]
        block = E.extract(mu)
        assert len(block) == 19
        for p, A in sorted(block.items()):
            result = E.test(p, mu, A)
            total = [x+int(y) for x,y in zip(total,result)]
            digest.update(repr((p,mu,sorted(A.items()))).encode("ascii")+b"\n")
            if not A:
                continue
            M = max(j for i,j in A)
            lowq = min(i for i,j in A)
            lowt = min(j for i,j in A if i == lowq)
            k = M+1
            v = E.quotient(A,k)
            lo = k*lowq+lowt
            assert not any(v[:lo]) and v[lo] == A[lowq,lowt]
            # Each large-k chamber has nonnegative Newton coefficients.
            # Its value at the origin therefore suffices for strict positivity
            # everywhere in it: k=M+1 for both fixed-s and bulk chambers.
            if min(v[lo:]) <= 0:
                gap_failures.append((p,mu,lo))
            if p==mu or len(mu)==15:
                from collections import Counter
                F = {(0,0):1} if p==mu else {(E.arm(p),0):1}
                factors = ([(row-j,1+sum(x>=j for x in p[i+1:]))
                            for i,row in enumerate(p) for j in range(1,row+1)]
                           if p==mu else [(0,j) for j in range(1,16)])
                for a,b in factors:
                    new = Counter(F)
                    for (i,j),z in F.items():
                        new[i+a,j+b] -= z
                    F = {ij:z for ij,z in new.items() if z}
                assert F == A
        if count%22==0:
            print("targets completed",count,"totals",total,"seconds",round(monotonic()-start,1),flush=True)
    print("FINAL",indices.start,indices.stop,indices.step,"pairs",19*len(indices),
          "nonzero; finite positive, internal zeros; Newton positive, zero, negative; actual negative:",total,
          "large-k origin gap failures",len(gap_failures),gap_failures[:2],
          "numerator SHA256",digest.hexdigest(),flush=True)

certify(range(0,176,2))
```
