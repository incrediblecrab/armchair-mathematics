```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import product
from math import comb, gcd, lcm
from time import monotonic
import numpy as np

start = monotonic()
R = int.bit_count

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def kk(n,r,step):
    v = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while C(a+1,i)<=n:
            a += 1
        n -= C(a,i)
        v += C(a,i+step)
    return v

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

fm = np.array([sum(1<<a for a in B) for B in five],dtype=np.uint32)
ns = np.array([len(B) for B in five],dtype=np.int16)
up = np.array([sum(1<<a for a in range(32) if any((a&b)==b for b in B))
               for B in five],dtype=np.uint32)
tr,full = [],[]
for s in range(32):
    code = {t:1<<i for i,t in enumerate(t for t in range(32) if t&s==t)}
    tr.append(np.array([sum(code[t] for t in {b&s for b in B}) for B in five],
                       dtype=np.uint32))
    full.append(np.uint32((1<<(1<<R(s)))-1))
flag = [a==b for a,b in zip(tr,full)]
sp = [[s for s in range(32) if R(s)==i] for i in range(5)]
seen = np.zeros((21,16,21,16),dtype=bool)
total = 0
for j,B in enumerate(five):
    js = np.flatnonzero((fm&up[j])==0)
    total += len(js)
    if not B:
        continue
    js = js[ns[js]>0]
    for s in sp[1]:
        js = js[(tr[s][js]|tr[s][j])==full[s]]
    h = []
    for i in (2,3,4):
        v = np.zeros(len(js),dtype=np.int16)
        for s in sp[i]:
            v += (tr[s][js]|tr[s][j])==full[s]
        for s in sp[i-1]:
            if flag[s][j]:
                v += flag[s][js]
        h.append(v)
    seen[ns[j]+ns[js],h[0],h[1],h[2]] = True
assert total==7828354 and seen.sum()==360
for n in range(2,21):
    tab[6,n] = pareto(tuple(map(int,x)) for x in np.argwhere(seen[n]))

# Keep the anchor term in the score at nine points. Suppose t unanchored
# shattered fours are necessary. In each of B and its complement look
# only at ranks 1..4. Let s_i be b_i plus a KK lower bound on the upper
# i-shadow of all strictly smaller members. That shadow cannot hit ANY
# shattered i-probe. Also b4<=126-t. The two halves must be compatible
# across the central levels. These cuts apply to every rank profile.
def grow(s,i):
    return kk(int(s),9-i,-1)

ids4 = np.arange(127)
up3 = np.array([grow(s,3) for s in range(85)])
up4 = np.array([grow(s,4) for s in range(127)])
partner = np.array([max(p for p in range(127) if up4[s]+p<=126
                        and up4[p]+s<=126) for s in range(127)])

@lru_cache(None)
def low3(e,u):
    dp = np.arange(10,dtype=int)  # singleton population; empty not selected
    for i,h in ((2,e),(3,u)):
        top = C(9,i)
        footprint = np.array([grow(s,i-1) for s in range(len(dp))])
        delta = np.arange(top+1)[:,None]-footprint
        dp = np.where((delta>=0)&(footprint<=top-h),dp+delta,-1000).max(axis=1)
    return dp

@lru_cache(maxsize=60000)
def rankcap(e,u,v,t):
    # For this last layer the rank-four footprint is allowed to be AT
    # MOST s; the actual population is bounded by the smaller of the two
    # terms below. Prefix monotonicity permits the largest feasible partner.
    span = ids4[:,None]-up3
    best = np.where((span>=0)&(up3<=126-v),
                    low3(e,u)+np.minimum(126-t,span),-1000).max(axis=1)
    return int(np.max(best+best[partner]))

@lru_cache(None)
def countspace(r):
    ws = [Fraction(C(r,i)-C(r,i-1),C(r,i)) if i<=r//2 else Fraction(0)
          for i in range(5)]
    den = lcm(*(w.denominator for w in ws))
    w = [int(x*den) for x in ws]
    out = []
    for e in range(C(r,2)+1):
        for u in range(min(C(r,3),kk(e,2,1))+1):
            for v in range(min(C(r,4),kk(u,3,1))+1):
                if r==9 and (not v or v>115):
                    continue
                val = w[0]+r*w[1]+e*w[2]+u*w[3]+v*w[4]
                if r==7:
                    # Each proper subset of a shattered set is unanchored:
                    # use its full and empty witnesses and the antichain
                    # condition. Thus the reported g>=21*t3 also pays
                    # for the entire lower shadow of the shattered fours.
                    val -= den*kk(v,4,-1)//5
                    assert den%5==0
                ball = val//den
                p = r+r*(r-1)+(r-2)*e+(r-3)*u+(r-4)*v
                # A shattered k-set needs k+1 distinct outside traces
                # along an increasing k+1-term chain of requested patterns.
                f5 = kk(v,4,1) if 2**(r-5)>=6 else 0
                f6 = kk(f5,5,1) if 2**(r-6)>=7 else 0
                out.append((e,u,v,16 if v else 8 if u else 4 if e else 1,
                            ball,p//r,(p+(r-5)*f5)//r,
                            (p+(r-5)*f5+(r-6)*f6)//r))
    return np.array(out,dtype=np.int32)

def pack(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

dirs = [(x,y,z) for x,y,z in product(range(-2,3),repeat=3)
        if gcd(gcd(abs(x),abs(y)),abs(z))==1]

@lru_cache(maxsize=12000)
def nondom(items):
    front = []
    for z in sorted(items,key=sum):
        if not any(all(v<=w for v,w in zip(p,z)) for p in front):
            front.append(z)
    return tuple(front)

def calc(r,n):
    V = countspace(r)
    V = V[(V[:,3]<=n)&(V[:,4]>=n)&(V[:,5+int(n>=32)+int(n>=64)]>=n),:3]
    if r==9:
        e,u,v = V.T
        need = np.maximum(1,(2268+189*e+144*u+84*v-252*n)//42+1)
        keep = (need<=v)&(need<=731-6*n)
        V,need = V[keep],need[keep]
        pre = len(V)
        V = V[[j for j,((e,u,v),t) in enumerate(zip(V,need))
               if rankcap(int(e),int(u),int(v),int(t))>=n],:]
    else:
        pre = len(V)
    if not len(V):
        return (),pre,0,0,0
    es,us,vs = V.T
    tops = [int(x.max()) for x in (es,us,vs)]
    em,um,vm = [[pack(x>=i) for i in range(top+1)]
                for x,top in zip((es,us,vs),tops)]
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
                            G[key] = max(G.get(key,-1),k if y==d else 0)
    # For the off-vertex complex the exact numbers at ranks 2,3,4
    # are e-d,u-i,v-b. Apply KK to those counts as well as to the link.
    kk2 = np.array([kk(i,2,1) for i in range(37)])
    kk3 = np.array([kk(i,3,1) for i in range(85)])
    masks = {}
    allmode = defaultdict(int)
    main = 0
    for (d,dup),G in groups.items():
        gen = nondom(frozenset(G))
        mini = nondom(frozenset(z for z,k in G.items() if k>0))
        minset = set(mini)
        for key in set(gen)|minset:
            me,se,mu,su,mv,sv = key
            for i in range(C(d,2)+1):
                e = (1+dup)*d+max(i,me,se-i)
                if e>tops[0]:
                    continue
                for b in range(min(C(d,3),kk(i,2,1))+1):
                    u = (1+dup)*i+max(b,mu,su-b)
                    v = (1+dup)*b+max(mv,sv-min(C(d,4),kk(b,3,1)))
                    if u>tops[1] or v>tops[2]:
                        continue
                    p = em[e]&um[u]&vm[v]
                    if not p:
                        continue
                    t = d,i,b
                    if t not in masks:
                        masks[t] = pack((us-i<=kk2[np.maximum(0,es-d)])&
                                        (vs-b<=kk3[np.maximum(0,us-i)])&
                                        (es-d<=C(r-1,2))&(us-i<=C(r-1,3))&
                                        (vs-b<=C(r-1,4)))
                    p &= masks[t]
                    if p:
                        allmode[t] |= p
                        if key in minset:
                            main |= p
    passed = main
    # Exact rational dual in integer directions. Prune a mode of a
    # single vertex only when even the other r-1 cheapest modes fail.
    for iteration in range(3 if r==9 else 1):
        before = sum((p&passed).bit_count() for p in allmode.values())
        for x,y,z in dirs:
            if not passed:
                break
            bins = defaultdict(int)
            vals = {}
            for t,p in allmode.items():
                p &= passed
                if p:
                    c = x*t[0]+y*t[1]+z*t[2]
                    vals[t] = c
                    bins[c] |= p
            obs = x*2*es+y*3*us+z*4*vs
            if r<9:
                ok = 0
                for c,p in bins.items():
                    ok |= p&pack(obs>=r*c)
                passed &= ok
                continue
            mm = np.full(len(V),10000,dtype=np.int32)
            rem = passed
            for c,p in sorted(bins.items()):
                fresh = rem&p
                if fresh:
                    buf = fresh.to_bytes((len(V)+7)//8,"little")
                    loc = np.unpackbits(np.frombuffer(buf,dtype=np.uint8),
                                        bitorder="little")[:len(V)].astype(bool)
                    mm[loc] = c
                    rem &= ~p
                    if not rem:
                        break
            passed &= pack((mm<10000)&(r*mm<=obs))
            slack = obs-(r-1)*mm
            allow = {c:passed&pack(slack>=c) for c in bins}
            for t,c in vals.items():
                allmode[t] &= allow[c]
        if not passed or before==sum((p&passed).bit_count() for p in allmode.values()):
            break
    front = pareto(tuple(map(int,V[j])) for j in range(len(V)) if (passed>>j)&1)
    return front,pre,len(V),main.bit_count(),passed.bit_count()

for r in (7,8,9):
    points = 0
    for n in (range(2,C(r,r//2)+1) if r<9 else range(64,110)):
        f,pre,rank,initial,last = calc(r,n)
        tab[r,n] = f
        points += len(f)
        if r==9:
            print("size",n,"score / rank / split / incidence candidates",
                  (pre,rank,initial,last),"front sample",f[:3],
                  "seconds",round(monotonic()-start,1),flush=True)
        if monotonic()-start>269:
            break
    print("r",r,"last size",n,"front points",points,"seconds",round(monotonic()-start,1),
          flush=True)
    if monotonic()-start>269:
        break
```
