```python
from itertools import combinations
from collections import Counter
from functools import lru_cache

# Use a divided target rather than attempting to lift every C4 avoider.
# Reserve packets from the large types. In the actual remainder force
# a zero modulo a subgroup by the Davenport constant, with a length
# coordinate. If every possible carry is absorbed by the packets,
# this certifies a 64- or 320-sum for EVERY lift of the formal labels.

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

def sx(cols):
    z = [0]
    for v in cols:
        z += [x^v for x in z]
    return z

def orbits(r,n):
    free = [x for x in range(1<<(r+1)) if x.bit_count()>1 and x.bit_count()%2]
    pos = {x:i for i,x in enumerate(free)}
    def tab(f):
        ys = [1<<pos[f(x)] for x in free]
        return [sx(ys[j:j+8]) for j in range(0,len(ys),8)]
    def apply(t,x):
        z = 0
        for row in t:
            z ^= row[x & 255]
            x >>= 8
        return z
    swap = []
    for i in range(r):
        m = 3<<i
        swap.append(tab(lambda x: x^m if (x&m).bit_count()==1 else x))
    ex = []
    for v in free:
        moves = []
        for i in bits(v):
            b = 1<<i
            moves.append(tab(lambda x: x^(v^b) if x!=v and x&b else x))
        ex.append(moves)
    pool = {sum(1<<j for j in a) for a in combinations(range(len(free)),n-r-1)}
    while pool:
        a = pool.pop()
        count,stack = 0,[a]
        while stack:
            x = stack.pop()
            count += 1
            for ts in [swap]+[ex[j] for j in bits(x)]:
                for t in ts:
                    y = apply(t,x)
                    if y in pool:
                        pool.remove(y)
                        stack.append(y)
        yield (0,)+tuple(1<<j for j in range(r))+tuple(free[j]>>1 for j in bits(a)),count

FULL = (1<<32)-1
sub = {1}
for j in range(5):
    nxt = set()
    for H in sub:
        for x in range(1,32):
            if not H>>x&1:
                nxt.add(H | sum(1<<(v^x) for v in bits(H)))
    sub |= nxt
assert len(sub)==374

def screen(p,r,heavy):
    n = len(p)
    alls = (1<<n)-1
    px = sx(p)
    by = [[s for s in range(1<<n) if s.bit_count()==k] for k in range(n+1)]
    @lru_cache(None)
    def layer(M,k):
        if not 0<=k<=M.bit_count():
            return 0
        z = 0
        for s in by[k]:
            if s&M==s:
                z |= 1<<px[s]
        return z

    # 32-block padding. H is any binary subgroup, viewed as 32H in G.
    # G/(32H) has d factors of order 32 and 5-d of order 64.
    # Include translations of the parity support for odd layer sizes.
    if n>=10 and layer(alls,10)&1:
        return {h:Counter({'ten blocks':len(by[h])}) for h in heavy}
    for d in range(5,1,-1):
        for L in (64,32):
            D = 315-32*d+L
            k = min(n,(635-D)//32)
            ls = list(range(L,D+1,L))
            if k<0 or ls[-1]>320:
                continue
            for M in by[k]:
                even,odd = FULL,FULL
                for l in ls:
                    opts = 0
                    for t in (64,320):
                        opts |= layer(M,(t-l)//32)
                    if (l//32)%2:
                        odd &= opts
                    else:
                        even &= opts
                if even.bit_count()<1<<d or odd.bit_count()<1<<d:
                    continue
                for H in sub:
                    if H.bit_count()!=1<<d or H & ~even:
                        continue
                    if any(all(odd>>(u^a)&1 for u in bits(H)) for a in range(32)):
                        return {h:Counter({f'32-block Hdim={d},L={L}':len(by[h])})
                                for h in heavy}

    # Reserve two 16-packets on each of n large types plus a third on
    # a subset J of the heavy types. For a required packet length k,
    # write the counts 1_U+2*1_Z. Z can use any point outside U or
    # in J. A full fixed-size XOR layer for Z absorbs arbitrary high
    # digits on U. Full low/high coverage does not use any light labels.
    @lru_cache(None)
    def fullcarry(J,k):
        low = 0
        for w in range(k%2,min(n,k)+1,2):
            z = (k-w)//2
            for u in by[w]:
                y = 1<<px[u]
                if not low&y and layer(alls^(u&~J),z)==FULL:
                    low |= y
            if low==FULL:
                return True
        return False

    res = {}
    for h in heavy:
        stat = Counter()
        for H in by[h]:
            reason = None
            if r==5:
                for L in (128,64):
                    D = 75+L  # C16^5, plus length modulo L
                    j = min(h,(635-D)//16-2*n)
                    if j<0:
                        continue
                    for J in by[j]:
                        if J&H!=J:
                            continue
                        if all(fullcarry(J,(320-l)//16) for l in range(L,D+1,L)):
                            reason = f'16-block L={L}'
                            break
                    if reason is not None:
                        break
            stat[reason or 'unresolved'] += 1
        res[h] = stat
    return res

for n in (11,10,9):
    hs = tuple(h for h in range(5,9) if n+h+12>=29)
    for r in (4,5):
        tot = {h:Counter() for h in hs}
        rem = Counter()
        for p,wt in orbits(r,n):
            out = screen(p,r,hs)
            for h,c in out.items():
                for reason,num in c.items():
                    tot[h][reason] += wt*num
                rem[h] += bool(c['unresolved'])
        for h in hs:
            print("n,rank,heavy:",n,r,h,"normalized placement counts:",
                  dict(tot[h]),"parity orbits with unresolved placements:",rem[h],flush=True)
```
