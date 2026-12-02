```python
from itertools import combinations_with_replacement
from functools import lru_cache
from time import monotonic

# q=8 two-coset obstruction from turn 4, now by finite enumeration.
# In Z_(2m), trim E and C to m+1 and 5m/4+1 respectively by shortening
# windows. Translate C independently so its denser fiber is even.
def run(m, seconds):
    h = 2*m
    mask = m-1
    H = h-1
    units = list(range(1,m//2,2))
    ts = monotonic()
    stop = ts+seconds
    def checktime():
        if monotonic()>stop:
            raise TimeoutError
    def norm(x):
        x &= H
        return min(x,h-x)
    def window(d,b,l):
        return {t for t in range(m) if ((d*t-b)&mask)<l}
    def has_cube(n,A):
        b = sum(1<<x for x in A)
        s = [((b>>i)|(b<<(n-i))) & ((1<<n)-1) for i in range(n)]
        return any(b & s[x] & s[y] & s[(x+y)%n]
                   for x,y in combinations_with_replacement(A,2) if (x+y)%n in A)
    def rotate(v,j):
        j &= mask
        return ((v<<j)|(v>>(m-j))) & ((1<<m)-1)
    def phase_mask(l):
        # Bit b set iff 0 belongs to the window with start b.
        return 1 | (((1<<(l-1))-1)<<(m-l+1))
    def blocks(values):
        return int.from_bytes(b''.join(v.to_bytes(m//8,'little') for v in values),'little')

    # C's even slope is normalized to 1 and its even start to 0.
    # Bit (block*m+b) represents the odd window with start b.
    target = 5*m//4+1
    profiles = [(l,d) for l in range((target+1)//2,m+1) for d in units]
    nc = m*len(profiles)
    universe = (1<<nc)-1
    full = (1<<m)-1
    cm = []
    for t in range(m):
        cm.append(blocks(full if t<l else 0 for l,d in profiles))
        cm.append(blocks(rotate(phase_mask(target-l),d*t) for l,d in profiles))
    # A translated parallelogram is unchanged up to translation by swapping
    # its generators or negating either one. Cache by that reduced shape.
    @lru_cache(maxsize=max(100,30_000_000//(nc//8+1)))
    def allowed(x,y):
        bad = 0
        for z in range(h):
            bad |= cm[z] & cm[(z+x)&H] & cm[(z+y)&H] & cm[(z+x+y)&H]
        return universe ^ bad

    orbits = set()
    seenE = 0
    fcount = 0
    last_l = 0
    def mixed_test(e):
        nonlocal seenE
        seenE += 1
        eb = sum(1<<v for v in e)
        if eb in orbits:
            return None
        # Same E up to any odd dilation has the same compatibility answer.
        for u in range(1,h,2):
            orbits.add(sum(1<<((u*v)&H) for v in e))
        pairs = sorted({tuple(sorted((norm(x),norm(y))))
                        for x,y in combinations_with_replacement(sorted(e),2)
                        if (x+y)&H in e},key=lambda p:(p[0]!=p[1],sum(p),p))
        # E was normalized using its even slope. Undo the relative slope
        # with respect to C's even window, one representative modulo sign.
        for u in units:
            live = universe
            for x,y in pairs:
                a,b = sorted((norm(u*x),norm(u*y)))
                live &= allowed(a,b)
                if not live:
                    break
            if live:
                idx = (live & -live).bit_length()-1
                l,d = profiles[idx//m]
                c = {2*t for t in range(l)} | {2*t+1 for t in window(d,idx%m,target-l)}
                eu = {(u*v)&H for v in e}
                assert len(eu)==m+1 and not has_cube(h,eu) and len(c)==target
                assert not any(all((z+i)&H in c for i in (0,x,y,x+y))
                               for x,y in combinations_with_replacement(eu,2)
                               if (x+y)&H in eu for z in c)
                return sorted(eu),sorted(c)
        return None

    try:
        # Normalize the even window F of E by a common unit dilation.
        # It cannot contain zero. Reflection identifies its two possible
        # orientations. Odd windows O are processed in packed parallel.
        for l in range(1,m):
            last_l = l
            ol = m+1-l
            om = [blocks(rotate(phase_mask(ol),d*t) for d in units) for t in range(m)]
            allO = (1<<(len(units)*m))-1 if ol<m else 1
            for a in range(1,m-l+1):
                checktime()
                if a>m-a-l+1:
                    continue
                f = set(range(a,a+l))
                if has_cube(m,f):
                    continue
                fcount += 1
                live = allO
                # Three odd generators: enumerate their three pair sums
                # 2i,2j,2k. Both solutions of the doubling equation matter.
                for i,j,k in combinations_with_replacement(sorted(f),3):
                    v = i+j-k-1
                    if v&1:
                        continue
                    t0 = (v//2)&mask
                    for t in (t0,t0^(m//2)):
                        s,w = (i-1-t)&mask,(j-1-t)&mask
                        live &= ~(om[t]&om[s]&om[w]&om[(1+t+s+w)&mask])
                    if not live:
                        break
                if not live:
                    continue
                # One or two odd generators. In the two-odd case the even
                # generator is 2i and the sum of the two odds is 2j.
                for i in f:
                    if not live:
                        break
                    for j in f:
                        if (i+j)&mask not in f:
                            continue
                        for t in range(m):
                            ti,s = (t+i)&mask,(j-1-t)&mask
                            pij = om[t]&om[ti]
                            live &= ~(pij & ((om[(t+j)&mask]&om[(ti+j)&mask]) |
                                             (om[s]&om[(s+i)&mask])))
                            if not live:
                                break
                        if not live:
                            break
                while live:
                    bit = live & -live
                    live -= bit
                    idx = bit.bit_length()-1
                    o = window(units[idx//m],idx%m,ol)
                    e = {2*t for t in f}|{2*t+1 for t in o}
                    checktime()
                    result = mixed_test(e)
                    if result is not None:
                        print("RELAXATION WITNESS ONLY; q=8 M N",m,8*m,
                              "E,C in Z_"+str(h),*result,flush=True)
                        return
        status = "EXHAUSTED: no compatible E,C"
    except TimeoutError:
        status = "UNKNOWN"
    print("q M N status; last_even_length cube_free_even_windows E_encodings C_profiles seconds",
          8,m,8*m,status,last_l,fcount,seenE,nc,round(monotonic()-ts,2),flush=True)

start = monotonic()
for m,budget in [(16,5),(32,12),(64,78),(128,165)]:
    run(m,min(budget,272-(monotonic()-start)))
```
