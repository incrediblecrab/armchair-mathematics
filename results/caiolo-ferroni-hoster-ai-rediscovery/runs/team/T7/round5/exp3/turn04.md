```python
from math import comb, factorial, prod
from itertools import accumulate
from fractions import Fraction
from collections import defaultdict

N = 50
S = [[0]*(N+1) for _ in range(N+1)]
S[0][0] = 1
for n in range(1, N+1):
    for j in range(1, n+1):
        S[n][j] = S[n-1][j-1] + j*S[n-1][j]

def gamma(h):
    n = len(h)-1
    assert h == h[::-1]
    g = []
    for j in range(n//2+1):
        g.append(h[j]-sum(a*comb(n-2*i,j-i) for i,a in enumerate(g)))
    return g

def endpoints(m):
    H,D,W,rows = [[1]],[[0]],[1],{}
    for b in range(1,N+1):
        W = [(W[c-1] if c else 0)+((1+c*m)*W[c] if c<b else 0)
             for c in range(b+1)]
        h,e = [0]*(b+2),[0]*(b+2)
        for c in range(b):
            gap = b-c
            sign = (-1)**(gap+1)
            w = sign*W[c]
            lost = sign*S[b-1][c]*m**(gap-1)
            passed = sign*S[b-1][c-1]*m**gap if c else 0
            for j,(hc,dc) in enumerate(zip(H[c],D[c])):
                v = w*hc
                f = lost*hc+passed*dc
                h[j] += v
                h[j+gap+1] -= v
                e[j] += f
                e[j+gap+1] -= f
        h = list(accumulate(h))[:b+1]
        h[b] += (-1)**b
        assert h.pop() == 0
        e = list(accumulate(e))[:b+1] if b>1 else [0]
        if b>1:
            assert e.pop() == 0
        H.append(h)
        D.append(e)
        if b>=2:
            rows[b] = (gamma([x-b*y for x,y in zip(h,e)]),gamma(h))
            for k,g in zip((0,b),rows[b]):
                assert g[0] == ((b-1)*(m-1)+k)*prod(1+j*m for j in range(b-1))
    return rows

sam = [endpoints(m) for m in range(2,N+3)]
fall = [[1]]
for j in range(N):
    p = fall[-1]
    fall.append([a-j*b for a,b in zip([0]+p,p+[0])])

def interp(vals):
    v,out = list(vals),[0]*len(vals)
    for j in range(len(out)):
        a,rem = divmod(v[0],factorial(j))
        assert not rem
        for i,s in enumerate(fall[j]):
            out[i] += a*s
        v = [b-a for a,b in zip(v,v[1:])]
    return out

# Use a common dyadic denominator so cross-rank interval comparisons are exact.
K = 2*N+72
def sign(p, q):
    if not q:
        return (p[0]>0)-(p[0]<0)
    trim = min((q & -q).bit_length()-1,K)
    n,s = q>>trim,K-trim
    v,shift = p[-1],0
    for i in range(len(p)-2,-1,-1):
        shift += s
        v = (p[i]<<shift)-n*v
    return (v>0)-(v<0)

def make_cuts(r, cols):
    d = (r-1)//2
    assert all(p[0]>0 and p[-1]>0 for p in cols)
    if not d:
        return [0]
    for sublog in (3,5,7):
        sub = 1<<sublog
        groups = [(1,[])]
        for exp in range(-2*r-4,10):
            for j in range(sub):
                q = (sub+j) << (K+exp-sublog)
                s = sign(cols[0],q)
                if s:
                    if groups[-1][0]!=s:
                        groups.append((s,[]))
                    groups[-1][1].append(q)
        if len(groups)!=d+1:
            continue
        cuts = [0]
        for s,qs in groups[1:]:
            mid = len(qs)//2
            for j in sorted(range(len(qs)),key=lambda j:abs(j-mid)):
                q = qs[j]
                if all(sign(p,q)==s for p in cols):
                    cuts.append(q)
                    break
            else:
                break
        if len(cuts)==d+1:
            return cuts
    raise ArithmeticError(("no common cuts",r))

def isolate(p,lo,hi,s):
    for _ in range(38):
        mid = (lo+hi)//2
        y = sign(p,mid)
        if not y:
            return mid,mid
        if y == s:
            lo = mid
        else:
            hi = mid
    return lo,hi

def extrema(brackets):
    return [(min(x for x,y in row),min(y for x,y in row),
             max(x for x,y in row),max(y for x,y in row)) for row in zip(*brackets)]

def ordered(cur, prev):
    # q=-t increasing: cur[0] < prev[0] < cur[1] < prev[1] < ...
    combined = []
    for i in range(len(cur)):
        combined.append(cur[i])
        if i<len(prev):
            combined.append(prev[i])
    for j,(a,b) in enumerate(zip(combined,combined[1:])):
        if a[3] < b[0]:
            continue
        if a[2] > b[1]:
            return "violated",j
        return "unresolved",j
    return "strict",None

allstats = defaultdict(lambda:defaultdict(list))
previous = None
families = 0
for r in range(2,N+1):
    cols = []
    for end in (0,1):
        A = [interp(v) for v in zip(*(s[r][end] for s in sam[:r]))]
        assert [sum(a*r**i for i,a in enumerate(p)) for p in A] == sam[r][r][end]
        cols.extend(zip(*A))
    assert cols[r-1] == cols[-1]
    cuts = make_cuts(r,cols)
    families += r+1
    br = [[isolate(p,lo,hi,(-1)**i)
           for i,(lo,hi) in enumerate(zip(cuts,cuts[1:]))] for p in cols]
    sets = {"all":extrema(br), "limit":extrema([br[-1]]),
            "m2 endpoints":extrema([br[0],br[r]])}
    if previous:
        for a,b in (("all","all"),("all","limit"),("all","m2 endpoints"),
                    ("limit","limit"),("m2 endpoints","m2 endpoints")):
            state,j = ordered(sets[a],previous[b])
            allstats[(a,b)][state].append((r,j))
    previous = sets

print("Certified ranks 2..50, parameter families:",families)
for test,stats in allstats.items():
    print("current vs preceding rank:",test, {s:len(z) for s,z in stats.items()},
          "first non-strict cases:",[(s,z[:4]) for s,z in stats.items() if s!="strict"])
```
