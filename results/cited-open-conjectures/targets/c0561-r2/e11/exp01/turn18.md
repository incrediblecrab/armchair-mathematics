```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb, gcd, lcm
from time import monotonic
import numpy as np

# Test the same score bound with exact six-point slice data and exact
# vertex incidences in the shattered complex. At vertex j the link's
# singleton, pair, triple counts (d,i,b) must sum across all vertices
# to (2*h2,3*h3,4*h4). Use integral separating directions for this test.
start = monotonic()
Q = 63
R = int.bit_count

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

def pareto(xs):
    ans = []
    best = [200]*85
    for e,u,v in sorted(set(xs)):
        if best[u]>v:
            ans.append((e,u,v))
            for j in range(u,85):
                best[j] = min(best[j],v)
    return tuple(ans)

small = defaultdict(set)
five = []
for r in range(6):
    pts = range(1<<r)
    inc = [sum(1<<a for a in pts if a&b not in (a,b)) for b in pts]
    def visit(P,B):
        if r==5:
            five.append(B)
        if B:
            var = 0
            for b in B:
                var |= b^B[0]
            if var==(1<<r)-1:
                h = Counter(R(s) for s in pts if 2<=R(s)<=4 and
                            len({b&s for b in B})==1<<R(s))
                small[r,len(B)].add((h[2],h[3],h[4]))
        while P:
            b = P&-P
            P ^= b
            a = b.bit_length()-1
            visit(P&inc[a],B+(a,))
    visit((1<<len(pts))-1,())
tab = {key:pareto(v) for key,v in small.items()}

# Join all labeled pairs of five-point antichains. Test shattering off
# the split by the UNION OF TRACES, not just the union of shattered sets.
fm = np.array([sum(1<<a for a in B) for B in five],dtype=np.uint32)
ns = np.array([len(B) for B in five],dtype=np.int16)
up = np.array([sum(1<<a for a in range(32) if any((a&b)==b for b in B))
               for B in five],dtype=np.uint32)
trace = []
full = []
for s in range(31+1):
    code = {t:1<<i for i,t in enumerate(subs(s))}
    trace.append(np.array([sum(code[t] for t in {b&s for b in B}) for B in five],
                          dtype=np.uint32))
    full.append(np.uint32((1<<(1<<R(s)))-1))
# Precompute shattering flags for each five-point family in rank-major order.
sp = {i:[s for s in range(32) if R(s)==i] for i in range(1,5)}
flag = [v==z for v,z in zip(trace,full)]
seen = np.zeros((21,16,21,16),dtype=bool)
total = active = 0
for j,B in enumerate(five):
    js = np.flatnonzero((fm&up[j])==0)
    total += len(js)
    if not B:
        continue
    js = js[ns[js]>0]
    for s in sp[1]:
        js = js[(trace[s][js]|trace[s][j])==full[s]]
    active += len(js)
    h = []
    for i in (2,3,4):
        v = np.zeros(len(js),dtype=np.int16)
        for s in sp[i]:
            v += (trace[s][js]|trace[s][j])==full[s]
        for s in sp[i-1]:
            if flag[s][j]:
                v += flag[s][js]
        h.append(v)
    seen[ns[j]+ns[js],h[0],h[1],h[2]] = True
assert total==7828354
for n in range(2,21):
    tab[6,n] = pareto(tuple(map(int,v)) for v in np.argwhere(seen[n]))
print("six-point exact labeled antichains",total,"full support",active,
      "count vectors",int(seen.sum()),"Pareto points",sum(len(tab[6,n]) for n in range(2,21)),
      "seconds",round(monotonic()-start,1),flush=True)

@lru_cache(None)
def kk(n,r):
    z = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while C(a+1,i)<=n:
            a += 1
        z += C(a,i+1)
        n -= C(a,i)
    return z

@lru_cache(None)
def countspace(r):
    ws = [Fraction(C(r,i)-C(r,i-1),C(r,i)) if i<=r//2 else Fraction(0)
          for i in range(5)]
    den = lcm(*(w.denominator for w in ws))
    w = [int(x*den) for x in ws]
    out = []
    for e in range(C(r,2)+1):
        for u in range(min(C(r,3),kk(e,2))+1):
            for v in range(min(C(r,4),kk(u,3))+1):
                if 189*max(e,6)+144*max(u,4)+42*max(v,1)>=252*Q-2268:
                    break
                if r==9 and (not v or v>115):
                    continue
                ball = (w[0]+r*w[1]+e*w[2]+u*w[3]+v*w[4])//den
                p = r+r*(r-1)+(r-2)*e+(r-3)*u+(r-4)*v
                f5 = kk(v,4) if (1<<(r-5))>=6 else 0
                out.append((e,u,v,16 if v else 8 if u else 4 if e else 1,
                            ball,p//r,(p+(r-5)*f5)//r))
    return np.array(out,dtype=np.int32)

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

dirs = [(x,y,z) for x,y,z in product(range(-2,3),repeat=3)
        if gcd(gcd(abs(x),abs(y)),abs(z))==1]

def calc(r,n):
    V = countspace(r)
    V = V[(V[:,3]<=n)&(V[:,4]>=n)&(V[:,5+int(n>=32)]>=n),:3]
    if r==9:
        V = V[189*V[:,0]+144*V[:,1]+42*V[:,2]<252*n-2268]
    if not len(V):
        return (),0,0,0
    es,us,vs = V.T
    tops = [int(x.max()) for x in (es,us,vs)]
    upsets = [[pack(x>=i) for i in range(top+1)] for x,top in zip((es,us,vs),tops)]
    em,um,vm = upsets
    # Group child front pairs by split degree and number of duplicate
    # coordinates. Duplicate columns may be equal OR complementary to the
    # split column. Each duplicates every link face, on a distinct probe
    # which is not shattered by either constant-column child.
    groups = defaultdict(dict)
    for k in range(1,n//2+1):
        for x in range(r):
            aa = tab.get((x,n-k),())
            if not aa:
                continue
            for y in range(r):
                bb = tab.get((y,k),())
                if not bb:
                    continue
                for d in range(max(0,x+y+1-r),min(x,y)+1):
                    dup = r-1-x-y+d
                    G = groups[d,dup]
                    for a in aa:
                        for b in bb:
                            key = tuple(z for s,t in zip(a,b) for z in (max(s,t),s+t))
                            G[key] = G.get(key,False) or y==d
    allmode = defaultdict(int)
    main = 0
    for (d,dup),G in groups.items():
        # A dominated six-tuple can be replaced by its dominator. Do
        # this independently for the minimum-column and unrestricted cases.
        fronts = []
        for items in (G,[z for z,val in G.items() if val]):
            front = []
            for z in sorted(items,key=sum):
                if not any(all(v<=w for v,w in zip(p,z)) for p in front):
                    front.append(z)
            fronts.append(front)
        keys = set(fronts[0])|set(fronts[1])
        minset = set(fronts[1])
        for me,se,mu,su,mv,sv in keys:
            ismin = (me,se,mu,su,mv,sv) in minset
            for i in range(C(d,2)+1):
                e = (1+dup)*d+max(i,me,se-i)
                if e>tops[0]:
                    continue
                for b in range(min(C(d,3),kk(i,2))+1):
                    u = (1+dup)*i+max(b,mu,su-b)
                    v = (1+dup)*b+max(mv,sv-min(C(d,4),kk(b,3)))
                    if u>tops[1] or v>tops[2]:
                        continue
                    p = em[e]&um[u]&vm[v]
                    if p:
                        allmode[d,i,b] |= p
                        if ismin:
                            main |= p
    passed = main
    # If m_j are the permissible vertex modes, in each direction z
    # the observed total must be >= r*min_j(z.m_j). Exact integer test.
    for x,y,z in dirs:
        if not passed:
            break
        obs = x*2*es+y*3*us+z*4*vs
        bycost = {}
        for (d,i,b),p in allmode.items():
            c = r*(x*d+y*i+z*b)
            bycost[c] = bycost.get(c,0)|p
        ok = 0
        for c,p in bycost.items():
            ok |= p&pack(obs>=c)
        passed &= ok
    before = passed.bit_count()
    # Stronger: each split has an *integral* mode, with exactly r
    # vertices in total. Near a supporting plane every mode having more
    # than the total available slack above the minimum is impossible.
    # Delete it; repeat until stable. Group parents with identical mode
    # sets only implicitly; no floating or heuristic pruning.
    if r==9:
        for iteration in range(4):
            old = sum((p&passed).bit_count() for p in allmode.values())
            for x,y,z in dirs:
                if not passed:
                    break
                costs = defaultdict(int)
                vals = {}
                for t,p in allmode.items():
                    p &= passed
                    if p:
                        c = x*t[0]+y*t[1]+z*t[2]
                        vals[t] = c
                        costs[c] |= p
                obs = x*2*es+y*3*us+z*4*vs
                mm = np.full(len(V),10000,dtype=np.int32)
                remaining = passed
                for c,p in sorted(costs.items()):
                    fresh = p&remaining
                    if fresh:
                        buf = fresh.to_bytes((len(V)+7)//8,"little")
                        choose = np.unpackbits(np.frombuffer(buf,dtype=np.uint8),
                                               bitorder="little")[:len(V)].astype(bool)
                        mm[choose] = c
                        remaining &= ~p
                passed &= pack((mm<10000)&(r*mm<=obs))
                residual = obs-(r-1)*mm
                allow = {c:passed&pack(residual>=c) for c in costs}
                for t,c in vals.items():
                    allmode[t] &= allow[c]
            if sum((p&passed).bit_count() for p in allmode.values())==old:
                break
    front = pareto(tuple(map(int,V[j])) for j in range(len(V)) if (passed>>j)&1)
    return front,len(V),before,passed.bit_count()

for r in (7,8,9):
    points = 0
    for n in (range(2,min(C(r,r//2),Q-1)+1) if r<9 else range(46,Q+1)):
        f,initial,plane,final = calc(r,n)
        tab[r,n] = f
        points += len(f)
        if r==9:
            print("size",n,"initial / plane / integral-mode survivors",(initial,plane,final),
                  "front",f[:12],"seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>267:
            break
    print("dimension",r,"last size",n,"front points",points,"seconds",
          round(monotonic()-start,1),flush=True)
    if monotonic()-start>267:
        break
```
