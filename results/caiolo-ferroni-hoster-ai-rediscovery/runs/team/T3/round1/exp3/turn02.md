```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
import numpy as np

A, B, C, D = 3, 12, 48, 192
nonbases = {A|B, A|C, A|D, B|C, B|D}
nr = [min(4, m.bit_count()) - (m in nonbases) for m in range(256)]
bits = [1 << i for i in range(8)]
cl = [sum(b for b in bits if nr[m|b] == nr[m]) for m in range(256)]
marks = {"AC": (1, 16), "CD": (16, 64)}
e = 4

@lru_cache(None)
def flats(mark, s, t, minor):
    p, q = marks[mark]
    free = [b for b in bits if b not in (p, q) and (minor == "M" or b != e)]
    fixed = e if minor == "con" else 0
    shape = (1 << len(free), s+1, t+1)
    rk = np.full(shape, -1, dtype=int)
    for S, i, j in np.ndindex(shape):
        base = fixed | sum(b for h, b in enumerate(free) if S >> h & 1)
        m = base | (p if i == s else 0) | (q if j == t else 0)
        forbidden = (sum(free) & ~base) | (p if i == s-1 else 0) | (q if j == t-1 else 0)
        if not (cl[m] & forbidden):
            rk[S,i,j] = nr[m] - nr[fixed] + i+j - (i == s) - (j == t)
    R = int(rk[-1,-1,-1])
    assert R == 2+s+t-(minor == "con")
    return shape, [np.nonzero(rk == h) for h in range(R+1)]

def dual(mark, s, t, n, m, minor):
    shape, idx = flats(mark, s, t, minor)
    R = len(idx)-1
    f = [np.zeros((len(z[0]), h+1), dtype=object) for h,z in enumerate(idx)]
    f[0][0,0] = 1
    xH = np.zeros(R+1, dtype=object)
    for h in range(R+1):
        a = np.zeros(shape+(h+1,), dtype=object)
        a[idx[h]] = f[h]
        k = 1
        while k < shape[0]:
            w = a.reshape(-1, 2, k, *a.shape[1:])
            w[:,1] += w[:,0]
            k *= 2
        for axis, full in ((1,n),(2,m)):
            w = np.moveaxis(a, axis, 0)
            for j in range(len(w)-1, 0, -1):
                N = full if j == len(w)-1 else j
                for i in range(j):
                    w[j] += comb(N,i)*w[i]
        xH[:h+1] += (-1)**(R-h)*a[-1,-1,-1]
        for l in range(h+1,R+1):
            z = a[idx[l]] * (-1)**(l-h+1)
            for b in range(l-h+1):
                f[l][:,b:b+h+1] += z
    H = tuple(map(int,xH[1:]))
    assert xH[0] == 0 and H == H[::-1] and min(H) > 0
    return H

def ev(p, x):
    acc = 0
    for v in reversed(p):
        acc = acc*x+v
    return acc

def evenpart(p):
    if (len(p)-1) % 2:
        q = []
        prev = 0
        for c in p[:-1]:
            prev = c-prev
            q.append(prev)
        assert prev == p[-1]
        p = tuple(q)
    assert p == p[::-1]
    return p

def main():
    rows = defaultdict(list)
    basis = {}
    # Along a nested sequence of flat types, the multiplicity uses at most
    # one binom(n,k) with k<s: the first transition to a whole first block.
    # Likewise for the other block. Thus bidegree <= (s-1,t-1) exactly
    # suffices, not merely as a numerical interpolation assumption.
    for mark,s,t,minor in product(marks,(2,3,4),(2,3,4),("M","del","con")):
        vals = np.array([[dual(mark,s,t,s+i,t+j,minor) for j in range(t)]
                         for i in range(s)], dtype=object)
        test_n, test_m = 64, 2*t+3
        reconstructed = np.zeros(vals.shape[-1], dtype=object)
        for i,j in product(range(s),range(t)):
            p = tuple(map(int,np.diff(np.diff(vals,n=i,axis=0),n=j,axis=1)[0,0]))
            reconstructed += comb(test_n-s,i)*comb(test_m-t,j)*np.array(p,dtype=object)
            tag = (mark,s,t,minor,i,j)
            basis[tag] = p
            rows[2+s+t].append((tag,evenpart(p)))
        assert tuple(reconstructed) == dual(mark,s,t,test_n,test_m,minor)
    print("Exact Newton coefficient polynomials:",len(basis),flush=True)

    for r, group in sorted(rows.items()):
        k = (r-1)//2
        pols = [p for _,p in group]
        print("rank",r,"rows",len(pols),
              "min leading",min(p[-1] for p in pols),
              "min oriented endpoint at -1",
              min((-1)**((len(p)-1)//2)*ev(p,-1) for p in pols))
        # Search for one sequence of rational (in fact integer) separating
        # points that has the required signs on EVERY Newton coefficient.
        old = -1025
        points = []
        margins = []
        for i in range(1,k):
            run = []
            for x in range(old+1,-1):
                if all((-1)**i * ev(p,x) > 0 for p in pols):
                    run.append(x)
                elif run:
                    break
            if not run:
                print("NO integer separator at stage",i,flush=True)
                break
            old = run[len(run)//2]
            points.append(old)
            margins.append(min((-1)**i * ev(p,old) for p in pols))
        print("shared negative-tail separators:",points,"min signed evaluations:",margins,flush=True)

    delta = [a-b for (mark,s,t,minor,i,j),p in basis.items() if mark=="AC" and minor=="M"
             for a,b in zip(p,basis["CD",s,t,minor,i,j])]
    constant_delta = [a-b for (mark,s,t,minor,i,j),p in basis.items()
                      if (mark,minor,i,j)==("AC","M",0,0)
                      for a,b in zip(p,basis["CD",s,t,minor,0,0])]
    print("AC minus CD: minimum ordinary x coefficient over all Newton terms",min(delta),
          "; minimum over base terms (i,j)=(0,0)",min(constant_delta))
main()
```
