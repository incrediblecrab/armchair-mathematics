```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from math import lcm
from random import Random
from shutil import which
from time import monotonic

start = monotonic()
def log(*args):
    print(round(monotonic()-start, 2), *args, flush=True)

I = bytes(range(24))
def tab(p):
    return bytes.maketrans(I, p)
def inv(p):
    return bytes(p.index(i) for i in I)
def perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return bytes(p)
def cycles(p):
    seen = set()
    cs = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            cs.append(c)
    return sorted(cs,key=lambda c:(-len(c),c))

a = perm(list(range(23)))
b = perm(*[[j-1 for j in c] for c in [(3,17,10,7,9),(4,13,14,19,5),
                                       (8,18,11,12,23),(15,20,22,21,16)]])
def move(x,p):
    return sum(1<<p[j] for j in I if x>>j&1)

for exps in ([0,1,5,6,7,9,11],[0,2,4,5,6,10,11]):
    f = sum(1<<i for i in exps)
    code = [0]
    for j in range(12):
        v = (f<<j) | (1<<23)
        code += [x^v for x in code]
    C = set(code)
    if all(move(v,b) in C and move(v,a) in C for v in code):
        break
else:
    raise ArithmeticError("generators do not preserve extended Golay code")
assert len(C)==4096 and sum(x.bit_count()==8 for x in C)==759
log("Golay polynomial",exps,"other installed CAS",[(s,which(s)) for s in ("magma","julia","GAP","gap.sh")])

# T stores one actual Golay automorphism for every image of (0,1,2,3).
# K is the pointwise stabilizer of that tuple. Both groups fix infinity=23.
T = {I[:4]:I}
queue = [I]
K = {I}
kgens = []
gens = [tab(a),tab(b)]
for p in queue:
    for s in gens:
        q = p.translate(s)
        key = q[:4]
        if key not in T:
            T[key] = q
            queue.append(q)
        elif len(K)<48:
            k = q.translate(tab(inv(T[key])))
            if k not in K:
                kgens.append(tab(k))
                ks = [I]
                K = {I}
                for u in ks:
                    for v in kgens:
                        w = u.translate(v)
                        if w not in K:
                            K.add(w)
                            ks.append(w)
                assert len(K)<=48
assert len(T)==23*22*21*20 and len(K)==48
# The known order of the infinity stabilizer in Aut(Golay) is 10200960.
assert len(T)*len(K)==10200960
K = sorted(K)
queue22 = [p for p in queue if p[0]==0]
assert len(queue22)*48==443520
log("transversals ready")

def normalized(h,point0):
    cs = cycles(h)
    movable = [i for c in cs for i in c if i!=23 and not(point0 and i==0)]
    src = bytes(([0]+movable[:3]) if point0 else movable[:4])
    t = T[src]
    return t.translate(tab(h)).translate(tab(inv(t)))

def transporter(h,q,point0,first=False):
    # h has already been normalized. For g h = q g, choose the images
    # of four base points, then test only the 48 permutations above them.
    hc,qc = cycles(h),cycles(q)
    lens = {i:len(c) for c in hc for i in c}
    options = [[v for c in qc if len(c)==lens[i] for v in c if v!=23
                and (not point0 or (i==0)==(v==0))] for i in range(4)]
    partial = [b""]
    for i in range(4):
        nxt = []
        for u in partial:
            for v in options[i]:
                if v in u or (h[i]==i and q[v]!=v):
                    continue
                if any((h[j]==i and q[u[j]]!=v) or
                       (h[i]==j and q[v]!=u[j]) for j in range(i)):
                    continue
                nxt.append(u+bytes([v]))
        partial = nxt
    tq = tab(q)
    kh = [h.translate(tab(k)) for k in K]
    total = 0
    for u in partial:
        tt = tab(T[u])
        for k,r in zip(K,kh):
            if r.translate(tt)==k.translate(tt).translate(tq):
                if first:
                    return 1
                total += 1
    return total

def classes(point0):
    transversal = queue22 if point0 else queue
    order = len(transversal)*48
    found = defaultdict(list)
    found[(1,)*24].append((I,1))
    mass = 1
    rng = Random(23114)
    for trial in range(10000):
        x = rng.choice(K).translate(tab(rng.choice(transversal)))
        n = lcm(*(len(c) for c in cycles(x)))
        y = I
        tx = tab(x)
        for j in range(1,n):
            y = y.translate(tx)
            typ = tuple(map(len,cycles(y)))
            if any(transporter(rep,y,point0,True) for rep,_ in found[typ]):
                continue
            rep = normalized(y,point0)
            cent = transporter(rep,rep,point0)
            assert cent>0 and order%cent==0
            size = order//cent
            found[typ].append((rep,size))
            mass += size
            assert mass<=order
            if mass==order:
                log("complete class partition",order,"classes",
                    sum(map(len,found.values())),"samples",trial+1)
                return [item for group in found.values() for item in group]
    raise ArithmeticError(("incomplete classes",order,mass))

@lru_cache(None)
def ways(parts,energy,total):
    if energy<0 or total*total>energy*sum(t for t,r in parts):
        return 0
    if not parts:
        return int(energy==total==0)
    t,r = parts[0]
    return sum(ways(parts[1:],energy-t*y*y,total-t*y)
               for y in range(-6,7) if y%4==r and t*y*y<=energy)

def leech(h,energy,sign,pair=False):
    # Integer coordinates / sqrt(8). Impose sum(w)=4m mod 8 and
    # (v,w)=1 for v=(1^23,1+4*sign). For McL also w[0]+w[23]=-2.
    cs = cycles(h)
    masks = [(sum(1<<i for i in c),len(c)) for c in cs
             if 23 not in c and not(pair and 0 in c)]
    mult = Counter()
    for cw in code:
        if all((cw&m) in (0,m) for m,t in masks):
            mult[(cw>>23,cw&1 if pair else -1,
                  tuple(sorted((t,int(bool(cw&m))) for m,t in masks)))] += 1
    val = 0
    for (bi,b0,rest),freq in mult.items():
        for m in (0,1):
            parts = tuple(sorted(((t,(m+2*u)%4) for t,u in rest),reverse=True))
            for yi in range(-6,7):
                total = 8-sign*4*yi
                if yi%4!=(m+2*bi)%4 or total%8!=4*m:
                    continue
                if pair:
                    y0 = -2-yi
                    if y0%4!=(m+2*b0)%4:
                        continue
                    val += freq*ways(parts,energy-yi*yi-y0*y0,total-yi-y0)
                else:
                    val += freq*ways(parts,energy-yi*yi,total-yi)
    return val

hexads = [x for x in code if x.bit_count()==8 and x&1 and x>>23]
assert len(hexads)==77
for point0 in (True,False):
    reps = classes(point0)
    if point0:
        actions = ["HS/M22","McL/M22"]
        degrees = [100,2025]
        def fixed(h):
            return [1+sum(h[i]==i for i in range(1,23))+
                    sum(move(x,h)==x for x in hexads),leech(h,32,1,True)]
    else:
        actions = ["M24/M23","Co3/M23","Co2/M23"]
        degrees = [24,48600,4147200]
        def fixed(h):
            return [sum(h[i]==i for i in I),leech(h,32,1),leech(h,48,-1)]
    horder = sum(s for _,s in reps)
    rows = []
    for h,size in reps:
        fx = fixed(h)
        if h==I:
            assert fx==degrees,(actions,fx,degrees)
        assert all(fx)
        rows.append((size,fx))
        log("H",horder,"cycle lengths",dict(Counter(map(len,cycles(h)))),
            "size",size,"fix",fx)
    for j,name in enumerate(actions):
        # Each nonderangement occurs in exactly fix(g) point stabilizers.
        delta = 1-sum(Fraction(size,fx[j]) for size,fx in rows)/horder
        order = horder*degrees[j]
        D = delta*order
        assert D.denominator==1
        log("EXACT",name,"degree",degrees[j],"order",order,"D",D,
            "delta",delta,"325D-89|G|",325*D-89*order)
    ways.cache_clear()
```
