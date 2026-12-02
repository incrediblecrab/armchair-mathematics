```python
import os, tempfile, time
from pathlib import Path
from itertools import combinations
from collections import Counter, defaultdict
from functools import cache

work = Path(tempfile.mkdtemp(prefix="chow-mask-"))
base = r'''
from itertools import combinations
from collections import Counter, defaultdict
from functools import cache
from math import comb

def submasks(b):
    c = b
    while True:
        yield c
        if not c: break
        c = (c-1) & b

def span(xs):
    a = {0}
    for x in xs:
        if x not in a:
            a.update([v^x for v in a])
    return a

T = (1,11,14,15)
thin_rank = [len(span(t for j,t in enumerate(T) if b>>j&1)).bit_length()-1 for b in range(16)]

@cache
def geometry(n):
    # Point numbering: four-bit base in the low bits, form values above it.
    spaces = [(0,)]
    for bit in range(n):
        extra = []
        for P in spaces:
            seen = set()
            for a in range(1<<bit):
                if a in seen: continue
                coset = tuple(a^v for v in P)
                seen.update(coset)
                extra.append(P + tuple((1<<bit)|v for v in coset))
        spaces.extend(extra)
    spaces.sort(key=len)
    bits = [sum(1<<v for v in P) for P in spaces]
    index = {x:i for i,x in enumerate(bits)}
    local = {j:[[v for v in range(1<<j) if not ((v&a).bit_count()&1)]
                  for a in range(1,1<<j)] for j in range(1,n+1)}
    hyps = [tuple(index[sum(1<<P[v] for v in L)] for L in local[len(P).bit_length()-1])
            if len(P)>1 else () for P in spaces]
    return spaces,bits,hyps

class Catalog:
    def __init__(self):
        self.raw_index = {}
        self.raw = []
        self.state_index = {}
        self.states = []
        self.build = {}

    def add(self, n, mask):
        P, bits, hyps = geometry(n)
        thick = sum(1<<((u<<4)|s) for u in range(1<<(n-4))
                    for s in (4,5,6,7,8,9,10) if s!=6 or (mask>>u)&1)
        ids = []
        for i,W in enumerate(P):
            p = len(W).bit_length()-1
            if p==0: key = (0,)
            elif p==1: key = (1, bool(bits[i]&thick), W[1] if W[1] in T else 0)
            else: key = (p,tuple(sorted(ids[j] for j in hyps[i])))
            z = self.raw_index.get(key)
            if z is None:
                z = len(self.raw)
                self.raw_index[key] = z
                B = sum(1<<j for j,t in enumerate(T) if bits[i]>>t&1)
                A = [v for v in W if thick>>v&1]
                allowable = {b for b in submasks(B)
                             if len(span(A+[t for j,t in enumerate(T) if b>>j&1]))==len(W)}
                counts = Counter({z:1})
                if p:
                    for h,m in Counter(ids[j] for j in hyps[i]).items():
                        for k,c in self.raw[h][4].items():
                            counts[k] += c*m
                    for k in counts:
                        if k!=z:
                            div = (1<<(p-self.raw[k][0]))-1
                            counts[k], rem = divmod(counts[k],div)
                            assert rem==0
                self.raw.append((p,B,bool(A),allowable,counts))
            ids.append(z)
        return self.state(ids[-1],15)

    def state(self,z,b):
        if (z,b) in self.build: return self.build[z,b]
        p,B,dense,allowable,counts = self.raw[z]
        assert b in allowable
        tr = Counter()
        for u,m in counts.items():
            pu,Bu,Au,ok,_ = self.raw[u]
            C = b&Bu
            for b0 in submasks(C):
                if b0 not in ok: continue
                # Exact vanishing on the retained thin points and not the others.
                f = Counter()
                for extra in submasks(C^b0):
                    f[pu-thin_rank[b0|extra]] += (-1)**extra.bit_count()
                if not any(f.values()): continue
                k = -1 if (u,b0)==(z,b) else self.state(u,b0)
                for e,v in f.items():
                    tr[k,e] += m*v
        sig = (p,dense,tuple(sorted((k,e,v) for (k,e),v in tr.items() if v)))
        k = self.state_index.get(sig)
        if k is None:
            k = len(self.states)
            self.state_index[sig] = k
            self.states.append(sig)
        self.build[z,b] = k
        return k

MASKS = (0,1,3,7,15,23,31,63,127,255)
'''
(work/"base.py").write_text(base)
exec(base)
import pickle
C = Catalog()
tops = {}
start = time.monotonic()
for m in MASKS:
    tops[7,m] = C.add(7,m)
    print("mask",m,"raw",len(C.raw),"compressed",len(C.states),
          "transition terms",sum(len(v[2]) for v in C.states),
          "seconds",round(time.monotonic()-start,1),flush=True)
# Rebuild the four controls with fewer forms, for coefficient-by-coefficient checks.
for n,m in [(4,0),(6,1),(5,1),(4,1)]:
    tops[n,m] = C.add(n,m)
with (work/"states.pkl").open("wb") as f:
    pickle.dump((C.states,tops),f)
print("workspace",str(work),"top IDs",tops,flush=True)
```
