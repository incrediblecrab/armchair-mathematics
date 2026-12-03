```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd
from time import monotonic
import numpy as np

def small_targets():
    q = 3
    planes = []
    for w in product(range(-3,4), repeat=q):
        if next((x for x in w if x),0) <= 0:
            continue
        if sum(max(0,x) for x in w)>3 or sum(max(0,-x) for x in w)>3:
            continue
        v = [sum(w[i:]) for i in range(q+1)]
        planes.extend((w,c) for c in range(min(v)+1,max(v)) if gcd(*w,c)==1)
    W = np.array([w for w,c in planes],dtype=np.int16)
    C = np.array([c for w,c in planes],dtype=np.int16)
    kept, known = [], {}
    out = defaultdict(list)
    for P in range(4,28):
        A = list(combinations(range(1,P),3))
        rows = np.packbits(np.array(A,dtype=np.int16) @ W.T == P*C,
                           axis=1,bitorder="little")
        for a,row in zip(A,rows):
            sig = int.from_bytes(row.tobytes(),"little")
            if sig not in known:
                known[sig] = any(sig & t == sig for t in kept)
                if not known[sig]:
                    kept.append(sig)
                    out[P].append(a)
    assert sum(map(len,out.values())) == 3151
    return out

def marked_reps(m,P,As):
    n = m*P
    units = [u for u in range(1,n) if gcd(n,u)==1 and u%m in (1,m-1)]
    lengths = [z for z in product(range(1,m+1),repeat=3) if sum(z)==10-m]
    seen = set()
    for A in As:
        for z in lengths:
            K = tuple(zip((0,*A),(m,*z)))
            if K in seen:
                continue
            partial = [(a,l) for a,l in K if l<m]
            where = {a:i for i,(a,l) in enumerate(partial)}
            stabilizer = []
            for a0,l0 in K:
                if l0 != m:
                    continue
                for u in units:
                    image = tuple(sorted(((u*(a-a0)%P,l) for a,l in K)))
                    seen.add(image)
                    if image == K:
                        phase_map = []
                        for a,l in partial:
                            b,h0 = u*(a-a0)%P, u*(a-a0)//P
                            d = 1 if u%m==1 else -1
                            phase_map.append((where[b],d,(h0-(l-1 if d<0 else 0))%m))
                        stabilizer.append(tuple(phase_map))
            stabilizer = set(stabilizer)
            used = set()
            for tail in product(range(m),repeat=len(partial)-1):
                h = (0,*tail)
                if h in used:
                    continue
                for g in stabilizer:
                    hh = [0]*len(h)
                    for i,(j,d,c) in enumerate(g):
                        hh[j] = (d*h[i]+c)%m
                    used.add(tuple((v-hh[0])%m for v in hh))
                fullpts = [a+j*P for a,l in K if l==m for j in range(m)]
                pts = [a+((b+j)%m)*P for (a,l),b in zip(partial,h) for j in range(l)]
                D = tuple(sorted(fullpts+pts))
                assert len(set(D))==10
                yield D
            assert len(used)==m**(len(partial)-1)

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

def anchor(D,n):
    S = set(D)
    p = next((t for t in D if t and n%t==0 and all((x+t)%n in S for x in D)),n)
    full = (1<<p)-1
    def rot(a,t):
        t %= p
        return ((a<<t)&full) | (a>>(p-t))
    singles = [sum(1<<j for j in {(x-y)%p for y in D}) for x in D]
    # Every mask in this dictionary contains placement 0, so its
    # multiplicity here is also its exact global multiplicity.
    W = {full:1}
    for b in singles:
        U = W.copy()
        for a,v in W.items():
            c = a & b
            U[c] = U.get(c,0)+v
        W = U
    sizes = {a:a.bit_count() for a in W}
    hist = Counter()
    for a,v in W.items():
        hist[sizes[a]] += v
    assert sum(hist.values())==1024
    ks = {k for k in hist if 2<=k<p}
    eligible = {k:sum(v for j,v in hist.items() if j>=k) for k in ks}
    ks = {k for k in ks if k*eligible[k]-(k-1)>1024}
    if not ks:
        return 0,0
    seen = set()
    maxpool = 0
    for a,k in sizes.items():
        if k not in ks or a in seen:
            continue
        seen.update(rot(a,-t) for t in bits(a))
        common = sum(1 for b in singles if a&b==a)
        if k*eligible[k]-(k-1)*(1<<common)<=1024:
            continue
        pool = {}
        for t in bits(a):
            for b,v in W.items():
                if sizes[b]>=k:
                    c = rot(b,t)
                    pool[c] = v
        w = sum(pool.values())
        if w<=1024:
            continue
        maxpool = max(maxpool,w)
        # Repeatedly discard a mask if even its entire compatible
        # neighborhood, including its own weight, cannot reach 1025.
        while w>=1025:
            removed = []
            for b in pool:
                loss = 0
                for c,v in pool.items():
                    if not b&c:
                        loss += v
                        if w-loss<1025:
                            removed.append(b)
                            break
            if not removed:
                return 2,maxpool
            for b in removed:
                w -= pool.pop(b)
    return int(maxpool>0),maxpool

T = small_targets()
start = monotonic()
print("m q P | selected labeled templates, affine classes, anchor exclusions, "
      "additional neighborhood exclusions, pending, largest pool seen",flush=True)
for m,f in [(4,496),(5,750),(6,648),(7,343)]:
    examples = []
    for P,As in T.items():
        stat = [0,0,0]
        worst = 0
        for D in marked_reps(m,P,As):
            result,pool = anchor(D,m*P)
            stat[result] += 1
            worst = max(worst,pool)
            if result==2 and len(examples)<5:
                examples.append((P,D,pool))
        print(m,3,P,len(As)*f,sum(stat),*stat,worst,flush=True)
    print("first pending for m =",m,examples,"seconds =",round(monotonic()-start,1),flush=True)
```
