```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

T = ((0,2), (2,4), (0,4), (4,6), (0,6), (6,8))
F = ((1,7), (3,5), (3,7))
# Additive encoding of Laurent exponent vectors, with balanced base-1024 digits.
E = tuple(1 << (10*j) for j in range(6))
offset = 512 * sum(E)
def digit(k, j):
    return (((k + offset) >> (10*j)) & 1023) - 512
def vec(k):
    return tuple(digit(k,j) for j in range(6))
def mul(A, B):
    C = defaultdict(int)
    for k,a in A.items():
        for l,b in B.items():
            C[k+l] += a*b
    return dict(C)

def p(a,b):
    return diagonal(*sorted((a,b)))
@cache
def diagonal(a,b):
    if b == a+1 or (a,b) == (0,8):
        return {0:1}
    if (a,b) in T:
        return {E[T.index((a,b))]:1}
    c,d = next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
    N = Counter(mul(p(a,c),p(b,d)))
    N.update(mul(p(a,d),p(b,c)))
    return {k-E[T.index((c,d))]:v for k,v in N.items()}

for a,b,c,d in combinations(range(9),4):
    assert mul(p(a,c),p(b,d)) == Counter(mul(p(a,b),p(c,d))) + Counter(mul(p(a,d),p(b,c)))
P = [p(*f) for f in F]
assert 65 * max(abs(v) for f in P for k in f for v in vec(k)) < 512
print("Ptolemy verified; (support size, sum of coefficients):",
      [(len(f),sum(f.values())) for f in P])

def layers(w):
    out = []
    for f in P:
        h = {k:sum(a*b for a,b in zip(w,vec(k))) for k in f}
        low = min(h.values())
        out.append(tuple(tuple(sorted((k,f[k]) for k in f if h[k]==low+t)) for t in (0,1)))
    return tuple(out)

@cache
def power(face, n):
    k,a = face[0]
    if len(face)==1:
        return {n*k:a**n}
    l,b = face[1]
    return {(n-t)*k+t*l:comb(n,t)*a**(n-t)*b**t for t in range(n+1)}

def first_layer(g,r):
    rows = {}
    mass = 0
    for i,(_,above) in enumerate(g):
        if not above:
            continue
        mass_i = r[i] * sum(v for _,v in above)
        A = {0:r[i]}
        for h,(face,_) in enumerate(g):
            n = r[h] - int(i==h)
            A = mul(A,power(face,n))
            mass_i *= sum(v for _,v in face)**n
        for k,v in mul(A,dict(above)).items():
            if k not in rows:
                rows[k] = [0,0,0]
            rows[k][i] = v
        mass += mass_i
    assert sum(map(sum,rows.values())) == mass
    return rows

def slices(rows,j):
    groups = defaultdict(list)
    for k,v in rows.items():
        q = digit(k,j)
        groups[k-q*E[j]].append((q,v))
    return groups

def mode_gap(line):
    maxima = [max(v[i] for _,v in line) for i in range(3)]
    modes = [[q for q,v in line if v[i]==h] for i,h in enumerate(maxima) if h]
    if len(modes)<2:
        return -1
    return max(min(abs(x-y) for x in A for y in B) for A,B in combinations(modes,2))

def powers(m):
    return sorted(set(permutations((m,m,1))))

candidates = {}
eligible = 0
for w in product((-1,0,1), repeat=6):
    if not any(w) or 0 not in w:
        continue
    g = layers(w)
    if max(len(face) for face,_ in g)>2 or not any(above for _,above in g):
        continue
    eligible += 1
    js = tuple(j for j in range(6) if not w[j])
    candidates.setdefault((g,js),w)

# Screen at m=2 only for overlapping summands and distinct modes, not for failures.
ranked = []
for (g,js),w in candidates.items():
    mixed = mixed2 = mixed3 = separated3 = maxgap = 0
    for r in powers(2):
        rows = first_layer(g,r)
        for j in js:
            for line in slices(rows,j).values():
                gap = mode_gap(line)
                if gap>=0:
                    mixed += 1
                    mixed2 += len(line)>=2
                    mixed3 += len(line)>=3
                    separated3 += gap>0 and len(line)>=3
                    maxgap = max(maxgap,gap)
    score = (mixed>0, separated3>0, maxgap, separated3, mixed3, mixed2, mixed)
    ranked.append((score,w,g,js))
selected, seen = [], set()
for score,w,g,js in sorted(ranked,key=lambda a:(tuple(-v for v in a[0]),a[1])):
    if g not in seen:
        selected.append((w,g,js))
        seen.add(g)
        if len(selected)==24:
            break
print("eligible weights, distinct (layers,directions), selected:",eligible,len(candidates),len(selected))
print("selected weights:",[w for w,_,_ in selected])

# Independent check of selected grade-one arrays against full m=2 products.
for r in powers(2):
    full = {0:1}
    for f,n in zip(P,r):
        for _ in range(n):
            full = mul(full,f)
    fullvec = {k:vec(k) for k in full}
    for w,g,js in selected:
        H = sum(n*sum(a*b for a,b in zip(w,vec(face[0][0]))) for n,(face,_) in zip(r,g))+1
        exact = {k:v for k,v in full.items() if sum(a*b for a,b in zip(w,fullvec[k]))==H}
        assert exact == {k:sum(v) for k,v in first_layer(g,r).items()}

for m in (4,8,16,32):
    count = Counter()
    best = example = failure = None
    largest_gap = -1
    for w,g,js in selected:
        for r in powers(m):
            rows = first_layer(g,r)
            for j in js:
                for key,line in slices(rows,j).items():
                    count["slices"] += 1
                    if len(line)==1:
                        count["mixed"] += sum(bool(x) for x in line[0][1])>=2
                        continue
                    line.sort()
                    lo,hi = line[0][0],line[-1][0]
                    vals = [0]*(hi-lo+1)
                    for q,v in line:
                        vals[q-lo] = sum(v)
                    count["gapped"] += len(line)!=len(vals)
                    count["length>=3"] += len(vals)>=3
                    gap = mode_gap(line)
                    count["mixed"] += gap>=0
                    count["disjoint_modes"] += gap>0
                    def location():
                        e = vec(key)
                        return (w,r,j+1,e[:j]+e[j+1:])
                    if gap>0 and (gap>largest_gap or
                                  (gap==largest_gap and example is not None and
                                   len(example[-1])<3<=len(line))):
                        largest_gap = gap
                        example = (location(),lo,[(q,tuple(v)) for q,v in line])
                    down = None
                    for t in range(len(vals)-1):
                        if vals[t]>vals[t+1] and down is None:
                            down = t
                        if vals[t]<vals[t+1] and down is not None:
                            count["nonunimodal"] += 1
                            if failure is None:
                                mid = min(range(down+1,t+1),key=vals.__getitem__)
                                failure = ("valley",location(),[(lo+s,vals[s]) for s in (down,mid,t+1)])
                            break
                    for t in range(1,len(vals)-1):
                        a,b,c = vals[t-1:t+2]
                        num,den = b*b,a*c
                        if den:
                            count["positive-neighbor tests"] += 1
                            if best is None or num*best[1]<best[0]*den:
                                best = (num,den,location(),lo+t,(a,b,c))
                        if num<den:
                            count["negative_LC"] += 1
                            if failure is None:
                                failure = ("negative LC",location(),lo+t,(a,b,c),num-den)
    print("m =",m,{k:count[k] for k in ("slices","length>=3","mixed","disjoint_modes",
          "positive-neighbor tests","gapped","negative_LC","nonunimodal")})
    print("minimum b^2/(ac), (w,r,j,fixed), q, (a,b,c):",
          (str(Fraction(*best[:2])),*best[2:]) if best else None)
    print("largest distance between summand mode sets:",max(0,largest_gap))
    if m==4:
        print("mode example: ((w,r,j,fixed),lo,[(q,three contributions)]):",example)
    if failure:
        print("WITNESS:",failure)
```
