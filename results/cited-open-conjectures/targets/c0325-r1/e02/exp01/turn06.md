```python
from itertools import combinations, product
from collections import Counter
from math import comb, isqrt

# The log gives no seed-size cutoff. Complete the size census: turn 5
# covered sizes 8--12; here test every other possible rank-three seed.
types = [
    ("+++++-----+---------", [18144,18873,19602,4802571,4801851,18145,18874,4802572,4801852]),
    ("+++++-----+--------+", [19440,4802409,4802490]),
    ("+++++-----+-------++", [19440,4802409,19521,4802490,19467,19548,4802439,4802520]),
    ("+++++-----++----++++", [13858782,13860969,11166585,12760908,10103703,11698026,12780591,13312032,11173146,13841313,10110291,11704614,12404481,12411042,12424146,10287528,11899348])
]
E = list(combinations(range(6),2))
P = list(combinations(range(6),3))
T = list(combinations(range(15),3))
FULL = (1<<15)-1
sizes = (3,4,5,6,7,13,14,15)
def parity(t):
    return (-1)**sum(x>y for x,y in combinations(t,2))
def bits(m):
    while m:
        v = m & -m
        yield v
        m ^= v

def geometry(ss,code):
    p = {t:1 if s=='+' else -1 for t,s in zip(P,ss)}
    def br(t):
        return parity(t)*p[tuple(sorted(t))] if len(set(t))==3 else 0
    d = [[[0]*15 for _ in E] for _ in E]
    for t in T:
        for r in range(3):
            e,f,g = (E[t[(r+k)%3]] for k in range(3))
            common = set(e)&set(f)
            if common:
                a, = common
                b, = set(e)-common
                c, = set(f)-common
                z = parity((a,b))*parity((a,c))*br((a,b,c))*br((*g,a))
                break
        else:
            z = code%3-1
            code //= 3
        i,j,k = t
        d[i][j][k]=d[j][k][i]=d[k][i][j]=z
        d[j][i][k]=d[k][j][i]=d[i][k][j]=-z
    assert code==0
    F,C = set(),set()
    for i,j in combinations(range(15),2):
        v = d[i][j]
        L = sum(1<<k for k,z in enumerate(v) if not z)
        if L in F:
            continue
        F.add(L)
        w = next(k for k in range(15) if v[k])
        fixed = sum(1<<k for k,z in enumerate(v) if z>0)
        for h in bits(L):
            k = h.bit_length()-1
            pos = sum(1<<l for l in range(15) if not v[l] and d[k][l][w]*v[w]>0)
            for A in (pos,L^h^pos):
                t = fixed|A
                C.update((t,t|h,FULL^t,FULL^(t|h)))
    assert len(C)==2+2*sum(f.bit_count()-1 for f in F)
    return tuple(sorted(F)),tuple(sorted(C))

# For n<=7 direct enumeration of the smaller private block is cheap.
# Rank-two flats through u must have monochromatic private elements;
# every other flat must have private color counts 1 and |flat|-1.
def nice(F):
    out = []
    rich = [f for f in F if f.bit_count()>2]
    delta = [0,0]+[comb(k-1,2) for k in range(2,16)]
    for n in sizes:
        for I in combinations(range(15),n):
            M = sum(1<<i for i in I)
            big = [g for f in rich if (g:=f&M).bit_count()>=3]
            if M in big:
                continue
            s = comb(n,2)-sum(delta[g.bit_count()] for g in big)
            D = (n-1)**2-4*(s-n+1)
            if D<0 or (d:=isqrt(D))**2!=D or (n-1-d)%2:
                continue
            a = (n-1-d)//2
            b = n-1-a
            if a<=0:
                continue
            # Each mark (u,R,G) must account for every same-color pair
            # on a rich flat. Once the rich-flat conditions hold, their
            # contributions are sum C(|f|-1,2) = C(a,2)+C(b,2), so no
            # monochromatic two-point flat can remain.
            assert sum(delta[g.bit_count()] for g in big)==comb(a,2)+comb(b,2)
            opts = []
            for u in bits(M):
                through = [g^u for g in big if g&u]
                away = [(g,g.bit_count()-1) for g in big if not g&u]
                for red in combinations(bits(M^u),a):
                    R = sum(red)
                    if any((R&g) not in (0,g) for g in through):
                        continue
                    if any((R&g).bit_count() not in (1,k) for g,k in away):
                        continue
                    opts.append(u)
                    break
            if opts:
                Q = tuple(1+min(k,a,b,n-1-k) for k in range(n))
                out.append((M,Q,opts))
    return out

# Cache by actual labelled chamber masks, compressed to consecutive bits.
# Reorienting at a chamber and renumbering bits preserve all distances,
# the splitting bit, and inclusion of the separation sets.
tested = {}
def test_shape(S,Q,n):
    if (Q,S) in tested:
        return tested[Q,S]
    allmask = (1<<n)-1
    assert len(S)==2*sum(Q) and allmask in S
    cols = [sum(1<<j for j,x in enumerate(S) if x>>i&1) for i in range(n)]
    allrows = (1<<len(S))-1
    ss = set(S)
    good = 0
    lat = {}
    for i in range(n):
        h = 1<<i
        side = [x for x in S if not h&x]
        for B in side:
            if B^h not in ss:
                continue
            hist = [0]*n
            for x in side:
                hist[(x^B).bit_count()] += 1
            if tuple(hist)!=Q:
                continue
            key = min(B,B^allmask)
            if key not in lat:
                c = [A^allrows if B>>j&1 else A for j,A in enumerate(cols)]
                up = []
                for x in S:
                    A = allrows
                    for v in bits(x^B):
                        A &= c[v.bit_length()-1]
                    up.append(A)
                principal = set(up)
                lat[key] = all(A&D in principal for j,A in enumerate(up) for D in up[:j])
            if lat[key]:
                good |= h
                break
    tested[Q,S] = good
    return good

def check(seeds,C):
    count,fail = Counter(),[]
    for M,Q,opts in seeds:
        n = len(Q)
        H = tuple(bits(M))
        # Up to six selected bits per chunk: fast integer packing.
        lo = M&255
        hi = M>>8
        L,U = pack[lo],pack[hi]
        sh = lo.bit_count()
        sparse = {x&M for x in C}
        B0 = min(sparse)
        S = tuple(sorted(L[y&255]|(U[y>>8]<<sh) for x in sparse if (y:=x^B0)>=0))
        passing = test_shape(S,Q,n)
        count[n,"seed"] += 1
        count[n,"choice"] += len(opts)
        for u in opts:
            if passing>>H.index(u)&1:
                count[n,"pass"] += 1
            else:
                fail.append((M,u))
    return count,fail

pack = []
for m in range(256):
    tab = [0]*256
    for s in range(1,256):
        h = s&-s
        tab[s] = tab[s^h] | ((1<<(m&(h-1)).bit_count()) if h&m else 0)
    pack.append(tab)
cache = {}
total, failures = Counter(),[]
for typ,(ss,codes) in enumerate(types):
    subtotal = Counter()
    for code in codes:
        F,C = geometry(ss,code)
        if F not in cache:
            cache[F] = nice(F)
        ct,f = check(cache[F],C)
        subtotal.update(ct)
        failures.extend((typ,code,*x) for x in f)
    total.update(subtotal)
    print("point type",typ,"representatives",len(codes),"additional seeds/choices/passes",
          tuple(sum(subtotal[n,k] for n in sizes) for k in ("seed","choice","pass")),
          "failures so far",len(failures),flush=True)
print("Additional sizes, representative totals (nice seeds, singleton choices, passing choices):",
      {n:tuple(total[n,k] for k in ("seed","choice","pass")) for n in sizes})
print("Distinct compressed chamber/target systems:",len(tested))
print("Failures:",len(failures),failures[:20])
```
