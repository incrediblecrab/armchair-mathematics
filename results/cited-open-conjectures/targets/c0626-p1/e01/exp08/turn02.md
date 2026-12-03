```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter

def mask(xs):
    return sum(1 << x for x in set(xs))

E = [[x for x in range(8) if b >> x & 1] for b in range(256)]
add = [[mask(x ^ y for x in a for y in b) for b in E] for a in E]
GL = [tuple((a if x & 1 else 0) ^ (b if x & 2 else 0) ^
            (c if x & 4 else 0) for x in range(8))
      for a,b,c in permutations(range(1,8),3) if a ^ b != c]
def layers(F):
    d = [1] + [0]*8
    for x in F:
        for i in range(8,0,-1):
            d[i] |= add[d[i-1]][1 << x]
    return d[::2]

seen, Fs = set(), []
for F in combinations_with_replacement(range(8),8):
    if F not in seen:
        Fs.append(layers(F))
        for g in GL:
            gf = [g[x] for x in F]
            for z in range(8):
                seen.add(tuple(sorted(x ^ z for x in gf)))
types = sorted({1} | {1 | (1 << x) for x in range(1,8)} |
               {mask((x,y,x^y)) for x,y in combinations(range(1,8),2)})

# Enlarging n by 4 with four more copies of any one type preserves BOTH
# old layers: use two new triples in the short layer, all four in the long
# layer, choosing identical pair sums. For n >= 13 some type occurs >= 4.
# Thus bases 8,10,12 cover every even n >= 8.
for n in (8,10,12):
    hist = Counter()
    failures = []
    for m in range(2,n-2):
        # Anchor ANY repeated independent type, even if a degenerate type
        # is more frequent. Every attained quotient point is a full 4-coset.
        for b in range(n-3-m+1):
            c = n-3-m-b
            if c > b:
                continue
            counts = [v for v in (b,c) if v]
            profiles = set()
            for ps in product(types,repeat=len(counts)):
                B = [0]*(n-2)
                for k in range(2,m+1):
                    B[k] = 1
                for a,p in zip(counts,ps):
                    T = [0]*len(B)
                    for k,v in enumerate(B):
                        if v:
                            for j in range(a+1):
                                T[k+j] |= add[v][(1,p,add[p][p])[min(j,2)]]
                    B = T
                profiles.add(tuple(B))
            for B,F in product(profiles,Fs):
                def layer(t):
                    v = 0
                    for h,f in enumerate(F):
                        k = t//2-h
                        if 0 <= k < len(B):
                            v |= add[f][B[k]]
                    return v
                A,D = layer(n),layer(2*n)
                key = bool(A & 1), A.bit_count() >= 2, bool(D & 1)
                hist[key] += 1
                if not key[0] or not (key[1] or key[2]):
                    failures.append((m,b,c,A,D))
    print("anchored",n,"(short has 0, >=2 short cosets, long has 0):",
          sorted(hist.items()),"failures:",len(failures),failures[:3])

# With no repeated independent type there are <=2 independent singletons:
# shrink all dependent types to {0}, a subset of each original pair sumset.
# With no singleton used, test which shared layers can be taken.
# For F of affine rank <=2, use two formal independent bits per singleton.
# Specializing those bits by ANY linear map into H preserves attainability.
for n in (8,10,12):
    for s in range(3):
        z = n-3-s
        allowed = [[h for h in range(0,9,2) if 0 <= (n-h)//2-j <= z]
                   for j in range(s+1)]
        assert set(range(2,9,2)) <= set(allowed[0])
        bad = tested = 0
        for F in combinations_with_replacement(range(4),8):
            f = layers(F)
            V = 0
            for v in f:
                V |= v
            L = 0
            for choices in product(range(4),repeat=s):
                j = sum(x != 0 for x in choices)
                offset = sum(x << (2+2*i) for i,x in enumerate(choices))
                for h in allowed[j]:
                    L |= f[h//2] << offset
            tested += 1
            bad += L.bit_count() != V.bit_count()*4**s
        print("unanchored",n,"singletons",s,"shared sizes without singles",
              allowed[0],"low-rank fibres",tested,"not full span",bad)
```
