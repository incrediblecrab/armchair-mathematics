```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from time import monotonic
from importlib.util import find_spec
from shutil import which

# In the u-by-n box, complementation turns the two endpoint tests into
# c(B,P;D), c(B,Q;D), where D=A^c and
# P=(d+1,d^(q-1)), Q=(d^q,1), d=u-v. The mixed content is P+Q.
# Thus we can search skew diagrams D/B of size q*d+1 instead of bounding u,n.

def lr_engine(cap):
    z = (0,) * len(cap)

    @lru_cache(None)
    def moves(before, now, t):
        # The new row, read right to left, must preserve the lattice word.
        hi = [cap[0]-now[0]]
        hi += [min(cap[j], now[j-1])-now[j] for j in range(1,len(cap))]
        suffix = list(accumulate(hi[::-1]))[::-1] + [0]
        if suffix[0] < t:
            return ()
        prevrow = tuple(b-a for a,b in zip(before,now))
        out = []
        def rec(j, left, x):
            if j == len(cap):
                # min inner-shape gap needed for strict columns:
                # current entries <=i must fit below preceding entries <i
                # or in columns to the left of the preceding row.
                lower = upper = need = 0
                for a,b in zip(x,prevrow):
                    lower += a
                    need = max(need,lower-upper)
                    upper += b
                out.append((tuple(a+b for a,b in zip(now,x)),need))
                return
            for v in range(max(0,left-suffix[j+1]),min(left,hi[j])+1):
                rec(j+1,left-v,x+(v,))
        rec(0,t,())
        return tuple(out)

    def advance(states,t,g,truncate=False):
        result = {}
        for (old,now),cnt in states.items():
            for new,need in moves(old,now,t):
                if need <= g:
                    key = (now,new)
                    val = result.get(key,0)+cnt
                    result[key] = min(3,val) if truncate else val
        return result

    start = {(z,z):1}
    def count(rows,gaps):
        states = start
        for t,g in zip(rows,(rows[0],)+tuple(gaps)):
            states = advance(states,t,g)
            if not states:
                return 0
        return sum(cnt for (_,now),cnt in states.items() if now == cap)
    return start,advance,count

@lru_cache(None)
def profiles(left,prev):
    if left == 0:
        return 1
    return sum((1 if prev == 0 else min(t,prev)+1)*profiles(left-t,t)
               for t in range(1,left+1))

def direct(inner,outer,content,M):
    inner = inner+(0,)*(len(outer)-len(inner))
    rows = tuple(M*(a-b) for a,b in zip(outer,inner))
    gaps = tuple(M*(a-b) for a,b in zip(inner,inner[1:]))
    return lr_engine(tuple(M*x for x in content))[2](rows,gaps)

def rebuild(d,q,rows,gaps):
    b = tuple(sum(gaps[i:]) for i in range(len(rows)))
    D = tuple(x+y for x,y in zip(b,rows))
    n = max(q+1,len(rows))
    u = max(d+1,D[0])
    A = tuple(x for x in (u-y for y in reversed(D+(0,)*(n-len(D)))) if x)
    B = tuple(x for x in b if x)
    tau = (u,)*(n-q)+(u-d,)*q
    w = B[0] if B else 0
    inner = (w+1,)*len(A)+(w,)
    outer = tuple(w+1+x for x in A)+(w+1,)+B
    return A,B,tau,inner,outer

def scan(q,d):
    P = (d+1,)+(d,)*(q-1)+(0,)
    Q = (d,)*q+(1,)
    cap = tuple(map(max,zip(P,Q)))
    mix = tuple(a+b for a,b in zip(P,Q))
    sz = q*d+1
    start,advance,_ = lr_engine(cap)
    mixed = lr_engine(mix)[2]
    hist = Counter()
    witnesses = {}
    def visit(left,rows,gaps,states):
        if not left:
            a = sum(cnt for (_,v),cnt in states.items() if v == P)
            b = sum(cnt for (_,v),cnt in states.items() if v == Q)
            if (a,b) not in ((1,2),(2,1)):
                return
            L = mixed(tuple(2*t for t in rows),tuple(2*g for g in gaps))
            assert L >= 2
            hist[a,b,L] += 1
            if (a,b) not in witnesses or L != 2:
                witnesses[a,b] = rows,gaps,L
            if L != 2:
                A,B,tau,inner,outer = rebuild(d,q,rows,gaps)
                H = [direct(inner,outer,tau,M) for M in (1,2)]
                print("CANDIDATE",q,d,A,B,tau,inner,outer,(a,b,L),H,flush=True)
                assert H == [3,4+L]
                raise SystemExit
            return
        for t in range(1,left+1):
            gs = range(max(0,t-rows[-1]),t+1) if rows else (t,)
            for g in gs:
                st = advance(states,t,g,True)
                if st:
                    visit(left-t,rows+(t,),gaps+((g,) if rows else ()),st)
    visit(sz,(),(),start)
    return hist,witnesses

begin = monotonic()
print("optional engines:", bool(find_spec("lrcalc")), which("g++"), flush=True)
shown = set()
total = Counter()
for q,d in sorted(((q,d) for q in range(1,11) for d in range(1,11)
                   if 2 <= q*d <= 10),key=lambda x:(x[0]*x[1],x)):
    h,w = scan(q,d)
    total.update(h)
    print("q,d",q,d,"profiles",profiles(q*d+1,0),"endpoint/mixed histogram",
          sorted(h.items()),"seconds",round(monotonic()-begin,1),flush=True)
    for ab,(r,g,L) in w.items():
        if ab not in shown and min(q,d) >= 2:
            A,B,tau,inner,outer = rebuild(d,q,r,g)
            H = [direct(inner,outer,tau,M) for M in (1,2,3)]
            print("direct example",ab,"r,g",r,g,"A,B,tau",A,B,tau,
                  "packed inner,outer",inner,outer,"H(1..3)",H,flush=True)
            assert H == [3,6,10]
            shown.add(ab)
    if monotonic()-begin > 200:
        break
print("total",sorted(total.items()),flush=True)
```
