```python
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import factorial, prod
import numpy as np

# Both remaining H=7 patterns have six light labels, each supplying one
# equal triple: (8^6,7,5^6) and (8^7,5^5,4). Test both simultaneously.
V = np.array(list(product(range(3), repeat=5)), dtype=np.int16)
p = np.array([81,27,9,3,1])
plus = (((V[:,None,:]+V[None,:,:])%3) @ p).tolist()
minus = ((V[None,:,:]-V[:,None,:])%3) @ p
neg = ((-V%3) @ p).tolist()
ALL = (1 << 243)-1

def bits(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

planes = [bits((V@a)%3==0) for a in V[1:] if a[np.flatnonzero(a)[0]]==1]

def templates(h):
    b,s = h+1,6-h
    rows = list(product(range(3),repeat=s))
    index = {x:i for i,x in enumerate(rows)}
    for pref in combinations_with_replacement(range(len(rows)),b-1):
        last = tuple((1-sum(rows[i][k] for i in pref))%3 for k in range(s))
        if index[last] < pref[-1]:
            continue
        I = pref+(index[last],)
        Y = np.array([rows[i] for i in I])
        if any(np.sum((-Y@z)%3)+sum(z)==6 for z in rows[1:]):
            continue
        X = np.column_stack((np.eye(b,dtype=int),Y))[1:].T
        yield list(map(int,X@p[:h])), factorial(b)//prod(factorial(n) for n in Counter(I).values())

def run(labels):
    d = np.zeros((11,243),dtype=bool)
    d[0,0] = True
    for x in labels*2:
        d[1:] |= d[:-1,minus[x]]
    B = [[bits(row) for row in layer[minus]] for layer in d]
    # Store every heavy packet count vector, by length and projected sum.
    # Mask U records labels used at least once; D records those used twice.
    heavy = defaultdict(list)
    for c in product(range(3),repeat=7):
        x = int((np.array(c)@V[labels]%3)@p)
        U = sum(1<<i for i,t in enumerate(c) if t)
        D = sum(1<<i for i,t in enumerate(c) if t==2)
        heavy[sum(c),x].append((U,D))

    def status(L):
        subs = [(0,0,0)]
        for i,x in enumerate(L):
            subs += [(m | (1<<i),j+1,plus[v][x]) for m,j,v in subs]
        # Fixed-size full sumset + fixed padding among the 20 packets.
        for k in range(4+len(L),11):
            a = 0
            for _,j,v in subs:
                if j<=k:
                    a |= B[k-j][v]
            if a==ALL:
                return "full layer"
        if len(L)<=3:
            a = 0
            for _,j,v in subs:
                a |= B[9-j][v]
            if a&1 and a.bit_count()>=81 and any(a&w==w for w in planes):
                return "hyperplane reserve"

        if any((15-j,neg[v]) in heavy for _,j,v in subs):
            return "15 packets"
        short = [(m,U,D) for m,j,v in subs if j<=3
                 for U,D in heavy.get((3-j,neg[v]),())]
        if short:
            for m,j,v in subs:
                for k in (3,6):
                    for U,D in heavy.get((k-j,neg[v]),()):
                        if any(not (m&m1 or U&D1 or D&U1) for m1,U1,D1 in short):
                            return "disjoint packet blocks"
        return "miss"

    # Every screen is hereditary in the sense required for pruning:
    # certificates for a subset of light positions stay valid on extension.
    # Generate only multisets whose every one-position deletion survived.
    prev = {()}
    counts = []
    statuses = Counter()
    for j in range(1,7):
        curr = set()
        for pref in sorted(prev):
            for x in range(pref[-1] if pref else 0,243):
                L = pref+(x,)
                if not all(L[:i]+L[i+1:] in prev for i in range(j-1)):
                    continue
                why = status(L)
                statuses[j,why] += 1
                if why=="miss":
                    curr.add(L)
        prev = curr
        counts.append(len(prev))
    ordered = sum(720//prod(factorial(n) for n in Counter(L).values()) for L in prev)
    return counts, ordered, min(prev,default=None), statuses

for h,expected in [(4,110),(5,87)]:
    total = misses = 0
    byreason = Counter()
    for labels,w in templates(h):
        c,n,ex,stats = run(labels)
        total += w
        misses += w*n
        byreason.update(stats)
        print("rank, heavy tails, basis weight, surviving light multisets at sizes 1..6,"
              " ordered six-light misses, first miss:", h,labels[h+1:],w,c,n,ex,flush=True)
    assert total==expected
    print("rank, ordered full-placement misses / tested on residual heavy templates:",
          h,misses,total*243**6)
    print("unweighted last-stage certificate counts:",
          {k:n for (j,k),n in byreason.items() if j==6},flush=True)
```
