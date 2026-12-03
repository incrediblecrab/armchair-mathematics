```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

def representatives(n):
    pairs = list(combinations(range(n), 2))
    loc = {p:i for i,p in enumerate(pairs)}
    m = len(pairs)
    perms = list(permutations(range(n)))
    contrib = np.zeros((m, 3, len(perms)), dtype=np.int32)
    for t,perm in enumerate(perms):
        for i,(a,b) in enumerate(pairs):
            x,y = perm[a],perm[b]
            w = 3**loc[min(x,y),max(x,y)]
            contrib[i,1,t] = w if x<y else 2*w
            contrib[i,2,t] = 2*w if x<y else w
    seen = bytearray(3**m)
    flags = np.frombuffer(seen, dtype=np.uint8)
    for code in range(len(seen)):
        if seen[code]: continue
        F = [0]*n
        digits = []
        z = code
        for a,b in pairs:
            z,d = divmod(z,3)
            digits.append(d)
            if d==1: F[a] |= 1<<b
            if d==2: F[b] |= 1<<a
        flags[contrib[np.arange(m),digits,:].sum(axis=0)] = 1
        yield F

def inds(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def rev(F):
    T = [0]*len(F)
    for i,f in enumerate(F):
        for j in inds(f): T[j] |= 1<<i
    return T

def expand(F,s):
    t = s
    for i in inds(s): t |= F[i]
    return t

def all_reached(F):
    s = 1
    while (t:=expand(F,s))!=s: s = t
    return s==(1<<len(F))-1

def cuts(F,T):
    n = len(F)
    R = [expand(F,f) for f in F]
    out = []
    for u in range(n):
        for v in range(n):
            if u==v or ((F[u]|T[u])>>v)&1: continue
            if any(not (R[l]>>v)&1 for l in inds(T[u])): continue
            out.append((u,v,1+((R[u]>>v)&1), F[v]&~R[u]))
    return out

def trap(n, C, branching):
    # Every active head must have a cut with all alternatives in the active set.
    h = (1<<n)-1
    while h:
        nxt = 0
        for u,v,c,k in C:
            if k and (h>>v)&1 and not (k&~h) and k.bit_count()<=(c if branching else 1):
                nxt |= 1<<v
        if nxt==h: break
        h = nxt
    return h

def test(F,T):
    C = cuts(F,T)
    if any(not k for _,_,_,k in C): return 3
    if trap(len(F),C,False): return 2
    if trap(len(F),C,True): return 1
    return 0

def describe(F):
    T = rev(F)
    C = cuts(F,T)
    if test(F,T) < test(T,F):
        F,T = T,F
        C = cuts(F,T)
    H = trap(len(F),C,True)
    cert = []
    for v in inds(H):
        sel = next((u,c,tuple(inds(k))) for u,w,c,k in C
                   if w==v and k and not (k&~H) and k.bit_count()<=c)
        cert.append((v,sel))
    return [tuple(inds(f)) for f in F], cert

examples = {}
for n in range(3,7):
    count = Counter()
    reps = 0
    for F in representatives(n):
        reps += 1
        if not all_reached(F): continue
        T = rev(F)
        if not all_reached(T): continue
        if all((F[i]|T[i]).bit_count()==n-1 for i in range(n)):
            count["tournament"] += 1
            continue
        f,b = test(F,T),test(T,F)
        grade = max(f,b)
        count[("survive","branch","cycle","empty")[grade]] += 1
        if grade in (1,2) and grade not in examples:
            examples[grade] = describe(F)
    print(n, "representatives",reps,"strong:",dict(count))
print("first cycle-only and branching-only examples (out-sets, head:(tail,c,K)):",examples)
```
