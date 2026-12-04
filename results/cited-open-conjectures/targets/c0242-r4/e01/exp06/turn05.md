```python
from math import comb, isqrt
from time import monotonic

# Is the top coordinate alone already enough to rule out the triples?
# Keep the lower coordinate out of the sieve so a one-row match is observable.
deadline = monotonic() + 230
T = range(273, 321)
limit = 30*T[-1] + 4
prime = bytearray(b'\1') * (limit+1)
prime[:2] = bytes(2)
for p in range(2, isqrt(limit)+1):
    if prime[p]:
        prime[p*p::p] = bytes((limit-p*p)//p+1)

def row(n):
    v = 1
    for k in range(n+1):
        yield v
        v = v*(n-k)//(k+1)

def exact_period(t, m):
    from itertools import combinations
    n = 30*t+4
    h = n//2
    low = [0]*m
    for k,b in enumerate(row(n-2)):
        low[(k-h+1)%m] += b
    top = [low[i-1]+2*low[i]+low[(i+1)%m] for i in range(m)]
    tab = {}
    for E in combinations(range(2,m//2,2),3):
        tab.setdefault(sum(top[r] for r in E), []).append(E)
    for O in combinations(range(1,m//2,2),3):
        for E in tab.get(sum(top[r] for r in O), ()):
            sel = {s*r % m for r in E+O for s in (-1,1)}
            M = [0]*4
            for k,b in enumerate(row(n)):
                if (k-h)%m in sel:
                    v = b if k%2 == 0 else -b
                    for i in range(4):
                        M[i] += v
                        v *= k
            assert len(sel) == 12 and M[0] == M[1] == 0
            d = sum(low[r] for r in E)-sum(low[r] for r in O)
            assert (d == 0) == (M == [0]*4)
            print("TOP EQUALITY",t,n,m,E,O,"four moments zero:",
                  [v == 0 for v in M],"low difference mod 1000000007:",
                  d % 1000000007,flush=True)
            return True
    return False

def run(t):
    n = 30*t+4
    h = n//2
    first = 2*((isqrt(n-1)+2)//2)
    lo = first
    prev = z = -1
    states = [0]
    peak = 1
    direct = cuts = 0
    for s in range(1,h,2):
        p = n-s
        if not prime[p]:
            continue
        if monotonic() > deadline:
            return "time",lo,peak,direct,cuts
        width = s-z
        while lo < width and lo <= h:
            if exact_period(t,lo):
                return "hit",lo,peak,direct,cuts
            lo += 2
            direct += 1
        if lo > h:
            break

        # States encode potential ones after the guaranteed-zero prefix [0,z].
        # Lucas and F(k)=F(n-k) make the top moment mod p twice this prefix sum.
        # Its binomial weights, counted back from s, are binom(s,i).
        W = [0]*width
        b = 1
        for i in range(width):
            k = s-i
            W[width-i-1] = (b if k%2 == 0 else -b) % p
            b = b*(s-i)//(i+1)
        old_width = prev-z
        if len(states) < 40:
            old = []
            for a in states:
                x = 0
                bits = a
                while bits:
                    u = bits & -bits
                    x += W[u.bit_length()-1]
                    bits -= u
                old.append((x%p,a))
        else:
            tables = []
            for i in range(0,old_width,8):
                table = [0]
                for w in W[i:min(i+8,old_width)]:
                    table += [x+w for x in table]
                tables.append(table)
            old = []
            for a in states:
                x = 0
                bits = a
                for tab in tables:
                    x += tab[bits & 255]
                    bits >>= 8
                    if not bits:
                        break
                old.append((x%p,a))
        def choices(start):
            L = [(0,0)]
            for i in range(start,width,2):
                v,bit = W[i],1<<i
                L += [((x+v)%p,a|bit) for x,a in L if a.bit_count()<6]
            return L

        A,B,C = sorted((old,choices(old_width),choices(old_width+1)),key=len)
        table = {}
        for x,a in C:
            table.setdefault(x,[]).append(a)
        if len(A)*len(B) > 160_000_000:
            return "work cap",lo,peak,direct,cuts
        evenbits = ((1 << (width+(width%2)))-1)//3
        oddbits = ((1<<width)-1) ^ evenbits
        new = []
        first_bit = width
        for idx,(x,a) in enumerate(A):
            if idx%64 == 0 and monotonic() > deadline:
                return "time",lo,peak,direct,cuts
            for y,bits in B:
                for c in table.get((-x-y)%p,()):
                    v = a|bits|c
                    if (v&evenbits).bit_count()>6 or (v&oddbits).bit_count()>6:
                        continue
                    new.append(v)
                    if v:
                        first_bit = min(first_bit,(v & -v).bit_length()-1)
            if len(new)>500_000:
                return "state cap",lo,peak,direct,cuts
        assert new and 0 in new
        peak = max(peak,len(new))
        cuts += 1
        states = [v >> first_bit for v in new]
        z += first_bit
        prev = s
        lo = max(lo,2*((z+1)//2+1))
        # Two reflected representatives in [0,m) have sum congruent to n
        # and strictly less than 2m<=n. If m>n/3 their sum is <=n-m.
        if z >= n//3 or lo > h:
            break
    else:
        return "unfinished",lo,peak,direct,cuts
    return "full",lo,peak,direct,cuts

done = []
for t in T:
    status,lo,peak,d,c = run(t)
    print("top-only",t,status,"first not excluded by prefix/short-period scan",lo,
          "peak states",peak,"direct periods",d,"completed cuts",c,flush=True)
    if status == "full":
        done.append(t)
    if status in ("time","hit") or monotonic() > deadline:
        break
print("All admissible periods excluded by the top row alone at t =",done,flush=True)
```
