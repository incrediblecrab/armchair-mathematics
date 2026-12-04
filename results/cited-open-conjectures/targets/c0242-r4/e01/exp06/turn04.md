```python
from itertools import combinations
from math import comb, isqrt
from time import monotonic

end = monotonic() + 235
TMAX = 1000
NMAX = 30*TMAX + 4
prime = bytearray(b'\1') * (NMAX+1)
prime[:2] = b'\0\0'
for p in range(2, isqrt(NMAX)+1):
    if prime[p]:
        prime[p*p::p] = bytes((NMAX-p*p)//p+1)

totals = [0]
for b in range(1, NMAX//4+1):
    totals.append(totals[-1] + comb((b-1)//2, 3)*comb(b//2, 3))

def domain(t):
    n = 30*t+4
    first = (isqrt(n-1)+2)//2
    last = n//4
    return last-first+1, totals[last]-totals[first-1]

def binrow(n):
    v = 1
    for k in range(n+1):
        yield v
        v = v*(n-k)//(k+1)

def direct(t, m):
    n = 30*t+4
    h = n//2
    v = [0]*m
    for k, b in enumerate(binrow(n-2)):
        v[(k-h+1) % m] += b
    u = [v[r-1]+2*v[r]+v[(r+1)%m] for r in range(m)]
    def key(A):
        a,b,c = A
        return u[a]+u[b]+u[c], v[a]+v[b]+v[c]
    E = {key(A): A for A in combinations(range(2,m//2,2),3)}
    for O in combinations(range(1,m//2,2),3):
        xy = key(O)
        if xy in E:
            A = E[xy]
            sel = {sg*r % m for r in A+O for sg in (-1,1)}
            M = [0]*4
            for k,b in enumerate(binrow(n)):
                if (k-h)%m in sel:
                    b *= (-1)**(k%2)
                    for i in range(4):
                        M[i] += b
                        b *= k
            assert len(sel) == 12 and M == [0]*4
            print("CERTIFICATE", t,n,m,A,O,M,flush=True)
            return True
    return False

def run(t):
    n = 30*t+4
    lo = 2*((isqrt(n-1)+2)//2)
    prev = z = -1
    prefixes = [((),())]
    directs = cuts = maxwidth = 0
    mask = (1<<32)-1
    for s in range(1, n//2, 2):
        p = n-s
        if not prime[p]:
            continue
        if monotonic() >= end:
            return "time", t, z
        # All surviving profiles vanish on 0..z. A window of length <=m
        # contains at most six selected weights of each parity.
        while lo < s-z and lo <= n//2:
            if direct(t,lo):
                return "match", t
            directs += 1
            lo += 2
        if lo > n//2:
            return "full", directs, cuts, maxwidth
        maxwidth = max(maxwidth,s-z)
        cuts += 1
        # Lucas and reflection reduce each even centered moment modulo p
        # to twice its prefix sum. Pack the two unsigned weights, without carry.
        B = [1]
        b = 1
        for d in range(1,min(s//2,s-z-1)+1):
            b = b*(s-d+1)//d
            B.append(b%p)
        W = {}
        for k in range(z+1,s+1):
            b = B[min(k,s-k)]
            W[k] = (b<<32) + b*((2*k-s)**2)%p
        def extensions(parity):
            ks = range(prev+1+((parity-prev-1)%2),s+1,2)
            for size in range(min(6,len(ks))+1):
                for A in combinations(ks,size):
                    w = sum(map(W.__getitem__,A))
                    yield (w>>32)%p, (w&mask)%p, A
        table = {}
        for x,y,A in extensions(0):
            table.setdefault(x*p+y,[]).append(A)
        groups = [[] for _ in range(7)]
        for x,y,A in extensions(1):
            groups[len(A)].append((x,y,A))
        new = []
        first_one = s+1
        for idx,(ev,od) in enumerate(prefixes):
            if idx%256 == 0 and monotonic() >= end:
                return "time", t, z
            e = sum(map(W.__getitem__,ev))
            o = sum(map(W.__getitem__,od))
            dx,dy = (o>>32)-(e>>32), (o&mask)-(e&mask)
            for group in groups[:7-len(od)]:
                for x,y,A in group:
                    key = ((dx+x)%p)*p + (dy+y)%p
                    for C in table.get(key,()):
                        if len(ev)+len(C) > 6:
                            continue
                        E,O = ev+C, od+A
                        new.append((E,O))
                        if E:
                            first_one = min(first_one,E[0])
                        if O:
                            first_one = min(first_one,O[0])
        assert new
        prefixes, prev, z = new, s, first_one-1
        lo = max(lo, 2*((z+1)//2+1))
        # Each reflected pair has a member at k<=floor(n/3):
        # for m<=n/3 this is immediate; otherwise its representatives
        # in [0,m) sum to at most n-m, since their sum is <2m<=n.
        if z >= n//3:
            return "full", directs, cuts, maxwidth
    return "incomplete", t, z

old = [domain(t) for t in range(273,321)]
cases = sum(x for x,y in old)
profiles = sum(y for x,y in old)
print("prior full domain through 320:", cases, profiles, flush=True)
directs = cuts = maxwidth = 0
last = 320
for t in range(321,TMAX+1):
    result = run(t)
    if result[0] != "full":
        print(result, flush=True)
        break
    _,d,c,w = result
    directs += d
    cuts += c
    maxwidth = max(maxwidth,w)
    x,y = domain(t)
    cases += x
    profiles += y
    last = t
    if t%25 == 0:
        print("through",t,"cumulative periods",cases,"parameter choices",profiles,
              "additional direct periods",directs,"prime cuts",cuts,
              "max window",maxwidth,flush=True)
print("FINAL through",last,"cumulative periods",cases,"parameter choices",profiles,
      "additional direct periods",directs,"prime cuts",cuts,"max window",maxwidth,flush=True)
```
