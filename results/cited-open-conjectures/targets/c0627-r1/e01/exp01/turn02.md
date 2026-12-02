```python
from itertools import product
from collections import Counter
import numpy as np

# Independent lower/upper caps on 0, the all-ones vector, and two
# classes of axes. Class sizes are fixed; the singleton caps are arbitrary.
def search(q, r, n):
    sizes = (1, 1, n, r-1-n)
    E = 2*(r+1)*(q-1) - r*(2*q-1)
    target = r*q

    # Store every lift pattern that has the correct length/height congruence.
    # x is the difference at the all-ones point, modulo q. x=0 cannot
    # work: all differences would be zero, whereas rq is not 0 modulo 2q.
    patterns = []
    for x in range(1, q):
        u = ((r-2)*x % q, x, -x % q, -x % q)
        for neg in product(*(range(a+1) for a in sizes)):
            total_d = sum(a*v-q*t for a,v,t in zip(sizes,u,neg))
            if (target-total_d) % (2*q):
                continue
            req, terms = [], []
            base = 0
            for i,(a,v,t) in enumerate(zip(sizes,u,neg)):
                req.extend((v if a>t else 0, q-v if t else 0))
                if a>t:
                    terms.append((2*i, v, 0, a-t))
                if t:
                    terms.append((2*i, 0, q-v, t))
                base += (a-t)*v + t*(q-v)
            if base <= target:
                assert (target-base) % 2 == 0
                patterns.append((max(req), base, tuple(req), terms))
    patterns.sort(key=lambda p: p[:2])
    patterns = [(np.array(req, dtype=np.int16), terms, (target-base)//2)
                for _,base,req,terms in patterns]

    single = [[] for _ in range(E+1)]
    for a,b,c in product(range(q), repeat=3):
        for d in range(min(q, E-a-b-c+1)):
            single[a+b+c+d].append((a,b,c,d))
    single = [np.array(s,dtype=np.int16).reshape(-1,4) for s in single]

    def batches():
        pieces, count = [], 0
        for a,b in product(range(q),repeat=2):
            h = E-n*(a+b)
            if h<0:
                continue
            w = sizes[3]
            for c in range(min(q,h//w+1)):
                for d in range(min(q,h//w-c+1)):
                    U = single[h-w*(c+d)]
                    if not len(U):
                        continue
                    v = np.empty((len(U),8), dtype=np.int16)
                    v[:,:4] = q-1-U
                    v[:,4:] = (q-1-a,q-1-b,q-1-c,q-1-d)
                    pieces.append(v)
                    count += len(v)
                    if count >= 20000:
                        yield np.concatenate(pieces)
                        pieces, count = [], 0
        if pieces:
            yield np.concatenate(pieces)

    # Independent coefficient count checks that no cap choice was omitted.
    coeff = [1]+[0]*E
    for a in sizes:
        for _ in range(2):
            coeff = [sum(coeff[h-j*a] for j in range(min(q,h//a+1)))
                     for h in range(E+1)]
    checked = failed = 0
    first = None
    for V in batches():
        checked += len(V)
        assert np.all(V @ np.repeat(sizes,2) == r*(2*q-1))
        for req, terms, need in patterns:
            if not len(V):
                break
            ix = np.flatnonzero(np.all(V >= req,axis=1))
            if not len(ix):
                continue
            W = V[ix]
            room = np.zeros(len(W),dtype=np.int16)
            for i,lo,hi,mult in terms:
                room += mult*np.minimum(W[:,i]-lo,W[:,i+1]-hi)
            # Once the differences are fixed, each remaining lower/upper
            # pair contributes exactly two terms without changing d.
            keep = np.ones(len(V),dtype=bool)
            keep[ix[room>=need]] = False
            V = V[keep]
        failed += len(V)
        if len(V) and first is None:
            first = tuple(map(int,V[0]))
    assert checked == coeff[E]
    return checked, failed, first

for q in (8,16):
    for r in range(5,q,2):
        rows = [search(q,r,n) for n in range(1,(r-1)//2+1)]
        print(dict(q=q,r=r,profiles_by_first_class_size=[v[0] for v in rows],
                   zero_witness_profiles=[(i+1,v[1],v[2]) for i,v in enumerate(rows)
                                          if v[1]]), flush=True)
```
