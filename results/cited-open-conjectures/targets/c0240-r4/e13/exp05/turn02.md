```python
from collections import Counter
from itertools import combinations_with_replacement

def canon(values):
    ids = {}
    return bytes(ids.setdefault(v, len(ids)) for v in values)

def forms(s):
    # A label is g*q + b*a + c.
    return [(g, b, u+c) for g,u in [(0,0),(0,1),(1,0)]
            for b,c in [(0,0),(0,2*s),(s,0)]]

def tripleforms(D):
    return [tuple(map(sum, zip(x,y,z)))
            for x,y,z in combinations_with_replacement(D,3)]

def val(f,q,a):
    g,b,c = f
    return (g*q+b*a+c) % (2*q)

def asymptotic(T):
    # Above q=54 at most one distinct exceptional line passes through (q,a):
    # intersecting b*a+c=h*q and b'*a+c'=h'*q gives q <= |b*c'-b'*c| <= 54.
    generic = canon((g%2,b,c) for g,b,c in T)
    patterns = {generic}
    lines = set()
    for (g1,b1,c1),(g2,b2,c2) in combinations_with_replacement(sorted(set(T)),2):
        g,b,c = g1-g2,b1-b2,c1-c2
        if b == 0:
            continue
        if b < 0:
            g,b,c = -g,-b,-c
        assert b <= 3 and abs(c) <= 9
        for h in range(g%2,b+1,2):
            # 55,57,59 cover the odd residue classes modulo 2*b.
            if any((h*q-c)%b == 0 and 5 <= (h*q-c)//b <= q-2
                   for q in (55,57,59)):
                lines.add((b,c,h))
    for b,c,h in lines:
        # Substitute a=(h*q-c)/b; two labeled triples agree identically
        # on this line iff the constant and the slope modulo 2*b agree.
        patterns.add(canon(((g*b+e*h)%(2*b), f*b-e*c) for g,e,f in T))
    return generic, patterns

def setbits(w):
    return tuple(i for i in range(w.bit_length()) if (w>>i)&1)

def census(D,n):
    # Build exactly the blocks through 0, and compute each hole's FULL
    # witness set independently by intersecting the individual point masks.
    blocks = [tuple((x-y)%n for x in D) for y in D]
    universe = set().union(*blocks)
    point = {x:sum(1<<((x-d)%n) for d in D) for x in universe}
    holes = set()
    for block in blocks:
        bits = sum(1<<x for x in block)
        sub = bits
        while sub:
            holes.add(sub)
            sub = (sub-1)&bits
    masks = {0:(1<<n)-1}
    for hole in sorted(holes):
        l = hole & -hole
        masks[hole] = masks[hole-l] & point[l.bit_length()-1]
    profiles = Counter((w & point[0],w.bit_count()) for w in masks.values())
    anchors = {}
    for hole,w in masks.items():
        if hole&1 and w.bit_count() >= 2:
            anchors.setdefault(w,hole)
    peak = {}
    for w,hole in anchors.items():
        m = w.bit_count()
        k = sum(weight for (p,r),weight in profiles.items() if r>=m and p&w)
        if m not in peak or k>peak[m][0]:
            peak[m] = k,setbits(hole),setbits(w)
    return (sum(v for (p,r),v in profiles.items() if r>=3), peak)

cache, rows, reps = {}, {}, {}
for s in (1,-1):
    F = forms(s)
    T = tripleforms(F)
    generic, large = asymptotic(T)
    seen = set()
    for q in range(13,62,2):
        for a in range(5,q-1):
            t = canon(val(f,q,a) for f in T)
            seen.add(t)
            key = s,t
            rows[q,a,s] = key
            if key not in cache:
                reps[key] = (q,a,s)
                cache[key] = census(tuple(val(f,q,a) for f in F),2*q)
    assert large <= seen
    print("sign, all types, q>54 types, exclusively small types:",
          s,len(seen),len(large),len(seen-large))
    print("generic representative and pools:",reps[s,generic],cache[s,generic])
    keys = [(s,t) for t in seen]
    peak2 = max(cache[k][1][2][0] for k in keys)
    print("maximum m=2 and first three maximizing representatives:",
          peak2,sorted((reps[k],cache[k][1][2]) for k in keys
                       if cache[k][1][2][0]==peak2)[:3])
    print("global peaks by exact minimum m:",
          {m:max((cache[k][1].get(m,(0,))[0] for k in keys)) for m in range(2,10)})
    print("seed singleton pool and all minimum-anchor peaks:",cache[rows[13,5,s]])
    print("m=2 pools over 512:",
          [(reps[k],cache[k][1][2]) for k in keys if cache[k][1][2][0]>512])

def scores(k):
    u,p = cache[k]
    return u,max(v[0] for m,v in p.items() if m>=3)
seen = set()
unequal = []
for q,a,s in rows:
    if s!=1:
        continue
    pair = rows[q,a,1],rows[q,a,-1]
    if pair in seen:
        continue
    seen.add(pair)
    plus,minus = map(scores,pair)
    if plus != minus:
        unequal.append(((q,a),plus,minus))
print("first representative and (+,-) (singleton pool, m>=3 peak), all unequal types:",
      unequal)
```
