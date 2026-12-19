```python
from itertools import combinations
from functools import lru_cache
from math import comb, isqrt
from time import monotonic

def primes_to(n):
    a = bytearray(b"\1") * (n + 1)
    a[:2] = b"\0\0"
    for i in range(2, isqrt(n) + 1):
        if a[i]:
            a[i*i::i] = bytes((n-i*i)//i + 1)
    return [i for i in range(2, n+1) if a[i]]

def binrow(n):
    row = [1]
    for k in range(n):
        row.append(row[-1]*(n-k)//(k+1))
    return row

def run(t, deadline):
    n = 30*t+4
    h = n//2
    m0 = 2*((isqrt(n-1)+2)//2)
    B = binrow(n)
    B2 = binrow(n-2)
    cuts = [n-p for p in reversed(primes_to(n)) if h < p <= n]
    # At a cut s=n-p<m, the prefix 0..s has at most six ones of each
    # parity: in one period there are exactly six residues of each parity.
    prefixes = [((), ())]
    prev = -1
    periods = profiles = completed = peak = seen_cuts = 0

    def finish_period(m):
        nonlocal periods, profiles, completed
        ne = (m//2-1)//2
        no = (m//2)//2
        periods += 1
        profiles += comb(ne,3)*comb(no,3)
        def offset(k):
            a = (k-h) % m
            return min(a, m-a)
        free = {offset(k) for k in range(prev+1, m) if (2*h-k)%m > prev}
        free -= {0, m//2}
        cache = {}
        def vec(r):
            if r not in cache:
                x = sum(B[(h+r)%m::m])
                y = sum(B2[(h-1+r)%m::m])
                cache[r] = (x,y)
            return cache[r]
        for ev, od in prefixes:
            fixed = set(ev + od)
            if any((2*h-k)%m <= prev and (2*h-k)%m not in fixed for k in fixed):
                continue
            R = {offset(k) for k in fixed}
            if 0 in R or m//2 in R:
                continue
            E = tuple(r for r in R if r%2 == 0)
            O = tuple(r for r in R if r%2)
            fe = sorted(r for r in free if not r%2)
            fo = sorted(r for r in free if r%2)
            if not (0 <= 3-len(E) <= len(fe) and 0 <= 3-len(O) <= len(fo)):
                continue
            def sums(fixed_r, available):
                for ext in combinations(available, 3-len(fixed_r)):
                    triple = fixed_r + ext
                    yield tuple(map(sum, zip(*(vec(r) for r in triple)))), triple
            even = dict(sums(E, fe))
            completed += comb(len(fe),3-len(E))*comb(len(fo),3-len(O))
            for xy, odd in sums(O, fo):
                if xy not in even:
                    continue
                even_r = even[xy]
                chosen = {a*r % m for r in even_r+odd for a in (1,-1)}
                assert len(chosen) == 12 and 0 not in chosen
                M = [sum((-1 if k%2 else 1)*b*k**i for k,b in enumerate(B)
                         if (k-h)%m in chosen) for i in range(4)]
                assert M == [0]*4
                print("CERTIFICATE", t,n,m,even_r,odd,M,flush=True)
                return True
        return False

    for s in cuts + [h]:
        for m in range(max(m0, 2*(prev//2+1)), min(h,s)+1, 2):
            if finish_period(m):
                return "match"
        if s == h:
            assert periods == (h-m0)//2+1
            print("FULL", t,n,"m",m0,"..",h//2*2,"periods",periods,
                  "profiles",profiles,"reached integer test",completed,
                  "peak prefixes",peak,"prime cuts",seen_cuts,flush=True)
            return "full"
        if monotonic() >= deadline:
            print("PARTIAL", t,n,"all eligible m through",s,"periods",periods,
                  "profiles",profiles,"reached integer test",completed,flush=True)
            return "time"
        p = n-s
        # Lucas: binom(n,k) mod p lives on [0,s] and its reflection.
        # For an even centered moment the reflected contribution is identical.
        @lru_cache(None)
        def v(k):
            b = comb(s, min(k,s-k)) % p
            return b, b*((2*k-n)**2) % p

        even_k = [k for k in range(prev+1,s+1) if k%2 == 0]
        odd_k = [k for k in range(prev+1,s+1) if k%2]
        def options(ks):
            out = []
            for j in range(min(6,len(ks))+1):
                group = []
                for A in combinations(ks,j):
                    u = sum(v(k)[0] for k in A)%p
                    w = sum(v(k)[1] for k in A)%p
                    group.append((u,w,A))
                out.append(group)
            return out
        even = []
        for g in options(even_k):
            d = {}
            for u,w,A in g:
                d.setdefault(u*p+w, []).append(A)
            even.append(d)
        odd = options(odd_k)
        new = []
        for ev,od in prefixes:
            x = (sum(v(k)[0] for k in od)-sum(v(k)[0] for k in ev))%p
            y = (sum(v(k)[1] for k in od)-sum(v(k)[1] for k in ev))%p
            allowed = even[:7-len(ev)]
            for group in odd[:7-len(od)]:
                for u,w,A in group:
                    key = ((x+u)%p)*p + (y+w)%p
                    for d in allowed:
                        for C in d.get(key, ()):
                            new.append((ev+C,od+A))
        prefixes = new
        seen_cuts += 1
        peak = max(peak,len(new))
        prev = s

start = monotonic()
for t in range(273,321):
    result = run(t,start+235)
    if result != "full" or monotonic()-start > 235:
        break
print("seconds",round(monotonic()-start,1),flush=True)
```
