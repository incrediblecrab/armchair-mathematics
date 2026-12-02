```python
from itertools import combinations
from collections import Counter, defaultdict
from math import comb

p = 31
P = [(x,y) for y in range(1,p) for x in range(p)]
N = len(P)
univ = (1 << N)-1
iv = [0]+[pow(i,-1,p) for i in range(1,p)]
axes = [(0,1,2), (0,1,6), (0,1,5,25), (0,1,3,7,15), (0,1,2,4,8,16)]
profiles = [[2,2,4,4,6,6], [1,3,3,4,6,6], [3,3,3,6,6], [1,5,5,5], [5,5,5]]
def bits(xs):
    return sum(1 << x for x in xs)

def budgets(r,left,lo):
    if not r:
        yield ()
    else:
        for d in range(lo,left//r+1):
            for tail in budgets(r-1,left-d,d):
                yield (d,)+tail

def viable(ds, caps, k, profile):
    us = [min(u,profile[d-k]) if d-k < len(profile) else u for d,u in zip(ds,caps)]
    if min(us)<1 or sum(us)<p-k:
        return False
    for i,(d,u) in enumerate(zip(ds,us)):
        for t in range(d+1,d+u+1):
            lim = min(t,30+k-t)
            rest = [min(v,lim-b) for j,(b,v) in enumerate(zip(ds,us)) if j!=i]
            if min(rest)>=1 and t-d+sum(rest)>=p-k:
                return True
    return False

work = [[] for _ in axes]
for i,A in enumerate(axes):
    k = len(A)
    for r in range(2,30//k+1):
        for ds in budgets(r,30,k):
            E = 30-sum(ds)
            us = tuple(min(30-d-max(ds[:j]+ds[j+1:]), E+(r-2)*min(k,d-k+1))
                       for j,d in enumerate(ds))
            if viable(ds,us,k,profiles[i]):
                work[i].append((ds,us))
assert list(map(len,work)) == [14,1,14,7,1]

# Allowed finite slope s means x+s*y is constant along the line.
lines = [[bits(q for q,(x,y) in enumerate(P) if (x+s*y)%p == b)
          for b in range(p)] for s in range(p)]
horizontal = [((1 << p)-1) << ((y-1)*p) for x,y in P]
line = [[lines[s][(x+s*y)%p] for s in range(p)]+[horizontal[q]]
        for q,(x,y) in enumerate(P)]
slope = [bytes(p if y==v else (u-x)*iv[(y-v)%p]%p for u,v in P) for x,y in P]

def union_table(entries):
    tab = [0]
    for e in entries:
        tab += [z|e for z in tab]
    return tab

chunks = tuple(range(0,p,6))
neighbor_lut = [[union_table(row[j:min(j+6,p)]) for j in chunks] for row in line]
images = [[bits((a-x)*iv[y]%p for a in A) for x,y in P] for A in axes]
eligible_lut = []
for image in images:
    forbidden = [bits(q for q,m in enumerate(image) if m>>s & 1) for s in range(p)]
    luts = []
    for j in chunks:
        tbl = union_table(forbidden[j:j+6])
        luts.append([univ ^ z for z in reversed(tbl)])
    eligible_lut.append(luts)

# Use the full affine group on slope sets. (x,y)->(x+c*y,e*y)
# fixes every axis point and sends s to (s-c)/e. Center B by its
# mean; the remaining equivalence is rotation in multiplicative exponents.
gen = next(g for g in range(2,p) if len({pow(g,j,p) for j in range(30)})==30)
powers = [pow(gen,j,p) for j in range(30)]
def half(indices):
    result = defaultdict(list)
    for n in range(12):
        for I in combinations(indices,n):
            vals = [powers[j] for j in I]
            result[n,sum(vals)%p].append((bits(I),bits(vals)))
    return result
left, right = half(range(1,15)), half(range(15,30))
def slope_orbits(d):
    for haszero in (0,1):
        w = d-haszero
        for (n,s),L in left.items():
            R = right.get((w-1-n,(-1-s)%p),())
            for em1,b1 in L:
                for em2,b2 in R:
                    em = em1|em2|1
                    twice = em | (em<<30)
                    z = em^1
                    stab = 1
                    while z:
                        bit = z & -z
                        rot = (twice >> (bit.bit_length()-1)) & ((1<<30)-1)
                        if rot < em:
                            break
                        stab += (rot == em)
                        z ^= bit
                    else:
                        yield b1|b2|2|haszero, 30//stab

def improve(candidates, best, k, image, neighbors):
    witness = None
    path = []
    def walk(z, chosen):
        nonlocal best,witness
        h = len(path)
        while h+z.bit_count()>best:
            bit = z & -z
            z ^= bit
            q = bit.bit_length()-1
            if h+1>best:
                best = h+1
                witness = tuple(path)+(q,)
            if h+1+z.bit_count()<=best:
                continue
            nxt = z & neighbors(q)
            if h+1+nxt.bit_count()<=best:
                continue
            # A newly saturated line through q must contain a previous
            # off-axis point since k>=3 and at most one axis point lies on it.
            if h+2>=k:
                row,sl,im = line[q],slope[q],image[q]
                for u in path:
                    s = sl[u]
                    m = row[s]
                    if (chosen&m).bit_count()+1+((im>>s)&1)>=k:
                        nxt &= ~m
            if h+1+nxt.bit_count()>best:
                path.append(q)
                walk(nxt,chosen|bit)
                path.pop()
    walk(candidates,0)
    return best,witness

def certify(A,B,qs):
    pts = [(a,0) for a in A]+[P[q] for q in qs]
    used = {(u-x)*iv[(y-v)%p]%p for (x,y),(u,v) in combinations(pts,2) if y!=v}
    assert not (bits(used) & ~B)
    rich = max(Counter(y for x,y in pts).values())
    for s in range(p):
        rich = max(rich,max(Counter((x+s*y)%p for x,y in pts).values()))
    assert rich==len(A) and len(pts)==len(set(pts))
    return len(used)

for d in (9,10,11):
    live = [i for i in range(len(axes)) if work[i]]
    if not live:
        break
    best = [0]*len(axes)
    wit = [None]*len(axes)
    count = coverage = 0
    for B,orbit in slope_orbits(d):
        count += 1
        coverage += p*orbit
        a,b,c,e,f,g = ((B>>j)&63 for j in chunks)
        cache = {}
        def neighbors(q):
            n = cache.get(q)
            if n is None:
                tab = neighbor_lut[q]
                n = cache[q] = (horizontal[q] | tab[0][a] | tab[1][b] | tab[2][c] |
                                tab[3][e] | tab[4][f] | tab[5][g])
            return n
        for i in live:
            tab = eligible_lut[i]
            z = tab[0][a]&tab[1][b]&tab[2][c]&tab[3][e]&tab[4][f]&tab[5][g]
            if z.bit_count()>best[i]:
                new,qs = improve(z,best[i],len(axes[i]),images[i],neighbors)
                if new>best[i]:
                    best[i],wit[i] = new,(B,qs)
    assert coverage==comb(p,d),(d,coverage,comb(p,d))
    print("d, slope orbits, labeled slope sets covered:",d,count,coverage,flush=True)
    for i in live:
        A = axes[i]
        B,qs = wit[i]
        used = certify(A,B,qs)
        assert len(qs)==best[i] and best[i]>=profiles[i][-1]
        profiles[i].append(best[i])
        before = len(work[i])
        work[i] = [(ds,us) for ds,us in work[i] if viable(ds,us,len(A),profiles[i])]
        print("axis, exact capacity, directions used by witness, budgets before/after:",
              A,best[i],used,before,len(work[i]),flush=True)
        if work[i]:
            print("remaining:",[ds for ds,us in work[i]],flush=True)
```
