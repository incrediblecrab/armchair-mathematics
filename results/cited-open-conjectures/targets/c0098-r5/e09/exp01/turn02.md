```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import gcd
import base64, json, tempfile, time, zlib
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="ray37-"))
lib = r'''
from functools import cache, lru_cache
from itertools import combinations
from collections import Counter
from math import gcd

@cache
def parts(n, m):
    if not n:
        return ((),)
    return tuple((v,) + t for v in range(1, min(n, m)+1) for t in parts(n-v, v))

def masses(n, q, mx):
    if q == 0:
        if n == 0:
            yield ()
        return
    for v in range((n+q-1)//q, min(mx, n-q+1)+1):
        for t in masses(n-v, q-1, v):
            yield (v,) + t

def bad(p, m, w):
    if w[0] == 1:
        return len(w) > gcd(p-1, m-1)
    return len(w) > 1 and w != (m, 1)

def assignments(p, m, q, strong):
    N = p-m
    R = {}
    for a in range(1, N-q+2):
        hi = p-1-m-a
        rows = []
        for w in parts(a, m):
            lo = max((m+a+2)//2, m+w[0]-1+int(strong and bad(p,m,w)))
            if lo <= hi:
                rows.append((w,lo,hi))
        if rows:
            R[a] = rows
    result = []
    for mass in masses(N,q,max(R)):
        if not all(v in R for v in mass):
            continue
        opts = [R[v] for v in mass]
        s = [0]*(q+1)
        s2 = [0]*(q+1)
        for i in reversed(range(q)):
            s[i] = s[i+1]+min(lo for w,lo,hi in opts[i])
            s2[i] = s2[i+1]+min(2*lo+len(w) for w,lo,hi in opts[i])
        rows = []
        def rec(i, start, budget, twice):
            if budget < s[i] or twice < s2[i]:
                return
            if i < q:
                for j in range(start,len(opts[i])):
                    w,lo,hi = opts[i][j]
                    if budget-lo < s[i+1]:
                        continue
                    rows.append((w,lo,hi))
                    rec(i+1, j if i+1<q and mass[i]==mass[i+1] else 0,
                        budget-lo, twice-2*lo-len(w))
                    rows.pop()
                return
            out = [0]*p
            W = [r[0] for r in rows]
            for j,w in enumerate(W):
                b = max(v[0] for h,v in enumerate(W) if h!=j)
                for k,v in enumerate(w[q-2:]):
                    out[k] = max(out[k],b+v-1)
            for t in range(1,m+1):
                if sum(w[0]>=t for w in W) < 2:
                    continue
                n = 1+sum(sum(v>=t for v in w) for w in W)
                for j in range((n+4)//2-q):
                    out[j] = max(out[j],2*t-1)
            out = tuple(v for v in out if v)
            free = budget-sum(out)
            if free < 0:
                return
            caps = []
            def put(j,rem):
                if j==q:
                    result.append((m,tuple(sorted(caps)),out))
                    return
                w,lo,hi = rows[j]
                lower = max(lo,caps[-1][1]) if j and w==rows[j-1][0] else lo
                for k in range(lower,min(hi,lo+rem)+1):
                    caps.append((w,k))
                    put(j+1,rem-(k-lo))
                    caps.pop()
            put(0, free)
        rec(0,0,p-1,2*(p-1+q)-4)
    assert len(set(result))==len(result)
    return result

@cache
def axes(p,m):
    seen = set()
    reps = []
    for tail in combinations(range(2,p),m-2):
        A = (0,1)+tail
        if A not in seen:
            reps.append(A)
            for a in A:
                for b in A:
                    if b!=a:
                        u = pow((b-a)%p,-1,p)
                        seen.add(tuple(sorted((u*(x-a))%p for x in A)))
    return tuple(reps)

@cache
def marks(p,b):
    if b==1:
        return ((0,),)
    seen = set()
    reps = []
    for tail in combinations(range(1,p),b-1):
        B = (0,)+tail
        if B not in seen:
            reps.append(B)
            seen.update(tuple(sorted((x-y)%p for x in B)) for y in B)
    return tuple(reps)

@lru_cache(maxsize=384)
def chord_rows(p,A):
    full = (1<<p)-1
    rows = [None]
    for t in range(1,p):
        u = pow(t,-1,p)
        base = sum(1<<((-a*u)%p) for a in A)
        rows.append(tuple(((base<<i)|(base>>(p-i)))&full for i in ((h*u)%p for h in range(p))))
    return rows

@cache
def local(p,m,w,k):
    b = w[0]
    inv = [0]+[pow(i,-1,p) for i in range(1,p)]
    bits = tuple(1<<v for v in range(p))
    stats = [0]*len(w)
    for A in axes(p,m):
        U = chord_rows(p,A)
        for B in marks(p,b):
            C0 = 0
            for y in B:
                C0 |= U[1][y]
            if C0.bit_count()>k:
                continue
            stats[0] += 1
            base = [(0,A),(1,B)]
            V = chord_rows(p,B)
            possible = []
            for t in range(2,p):
                ys = [(h,f) for h,(a,bm) in enumerate(zip(U[t],V[t-1]))
                      if (f:=C0|a|bm).bit_count()<=k]
                if len(ys)>=w[-1]:
                    possible.append((t,ys))
            def extend(j,C):
                if j==len(w):
                    check = {((y-z)*inv[(t-s)%p])%p
                             for (s,H),(t,J) in combinations(base,2) for z in H for y in J}
                    assert C==sum(bits[i] for i in check) and len(check)<=k
                    return tuple(base),tuple(sorted(check))
                r = w[j]
                prev = base[-1][0] if j>1 and w[j-1]==r else 1
                for t,Y in possible:
                    if t<=prev or any(t==s for s,_ in base[2:]) or len(Y)<r:
                        continue
                    eligible = []
                    for h,P in Y:
                        P |= C
                        if P.bit_count()>k:
                            continue
                        for s,H in base[2:]:
                            u = inv[(t-s)%p]
                            for y in H:
                                P |= bits[((h-y)*u)%p]
                        if P.bit_count()<=k:
                            eligible.append((h,P))
                    for group in combinations(eligible,r):
                        M = C
                        for _,v in group:
                            M |= v
                        if M.bit_count()>k:
                            continue
                        stats[j] += 1
                        base.append((t,tuple(h for h,_ in group)))
                        ans = extend(j+1,M)
                        base.pop()
                        if ans is not None:
                            return ans
                return None
            ans = extend(1,C0)
            if ans is not None:
                return ans,tuple(stats)
    return None,tuple(stats)

def contains(w, core):
    return len(w)>=len(core) and all(a>=b for a,b in zip(w,core))

def covered(assignment,m,core,k):
    return assignment[0]==m and any(l<=k and contains(w,core) for w,l in assignment[1])
'''
exec(lib)
(work/"lib.py").write_text(lib)
print("session artifacts:", str(work), flush=True)
data = {}
for p,blocks,strong in [(31,[(3,5),(3,6),(3,7)],False),
                        (37,[(3,5),(3,6),(3,7),(4,5)],True)]:
    rows = [a for m,q in blocks for a in assignments(p,m,q,strong)]
    passing = [a for a in rows if not any(bad(p,a[0],w) and k==a[0]+w[0]-1 for w,k in a[1])]
    print("regenerated (p, profiles, assignments, after tight):",p,
          len({(m,tuple(w for w,k in rays)) for m,rays,out in rows}),len(rows),len(passing),flush=True)
    assert (len(rows),len(passing))==({31:(395,18),37:(842,842)}[p])
    data[p] = passing

def pack(obj):
    return base64.b85encode(zlib.compress(json.dumps(obj,separators=(',',':')).encode(),9)).decode()

(work/"assignments.txt").write_text(pack(data))
start = time.monotonic()
for p,left in data.items():
    successes = []
    def test(m,w,k):
        global left
        matches = [a for a in left if covered(a,m,w,k)]
        if not matches:
            return
        tick = time.monotonic()
        ans,stats = local(p,m,w,k)
        if ans is None:
            left = [a for a in left if not covered(a,m,w,k)]
        else:
            successes.append((m,w,k))
        print("local",p,m,w,k,"exists",ans is not None,"prefix counts",stats,
              "assignments rejected",0 if ans is not None else len(matches),"left",len(left),
              "sec",round(time.monotonic()-tick,2),flush=True)
    for w,k in [((3,3),6),((3,3,2,2),7),((3,3,3,3),8),((3,3,3),7)]:
        test(3,w,k)
    if p==31:
        assert not left
    while left and time.monotonic()-start<180:
        options = {(m,w,k) for m,rays,_ in left for w,k in rays if bad(p,m,w)}
        options = [(m,w,k) for m,w,k in options if not any(mm==m and kk<=k and contains(ww,w)
                                                           for mm,ww,kk in successes)]
        if not options:
            break
        def priority(o):
            m,w,k = o
            hits = sum(covered(a,m,w,k) for a in left)
            return (hits / (1 + 3*(m-3)) / (1 + max(0,k-8)**2),-k,len(w),w)
        test(*max(options,key=priority))
    (work/f"remaining{p}.txt").write_text(pack(left))
    print("remaining",p,len(left),"by m,q:",Counter((m,len(rays)) for m,rays,_ in left))
    if left:
        print("remaining assignments base85/zlib/json:",pack(left),flush=True)
```

