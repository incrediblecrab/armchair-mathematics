```python
from collections import defaultdict
from itertools import combinations, product
from time import monotonic

# Keep the four interval radii coupled. Six independent pair-distance
# cutoffs can describe a rectangle that no factorial kernel ever uses.
edges = tuple(combinations(range(4), 2))
words = (("", "a", "u", "au", "ut"), ("", "c", "s", "su"),
         ("", "a", "t", "c", "ca", "ct", "st"))

def layers(case):
    W = {(0,)*5: 1}
    for words1,p in zip(words,case):
        ts = [tuple(w.count(v) for v in "acust") for w in words1]
        for _ in range(p):
            V = defaultdict(int)
            for pt,v in W.items():
                for step in ts:
                    V[tuple(i+j for i,j in zip(pt,step))] += v
            W = V
    S = defaultdict(list)
    for (i,k,l,m,h),v in W.items():
        S[k].append((i,l,m,h,v))
    return S

def point(I,L,S,H,off):
    z = (0,-L,-H+S-off,-I-H-off)
    return (abs(I),abs(S),abs(L-off),*(abs(z[i]-z[j]) for i,j in edges))

def buckets(layer,k):
    data = {}
    for side,off,kl,kr in ((1,2,k-1,k+1),(0,0,k,k)):
        for i,l,m,h,v in layer[kl]:
            for I,L,M,H,w in layer[kr]:
                key = i+I,l+L,m+M,h+H
                if not side and key not in data:
                    continue
                bucket = data.setdefault(key,{})
                pt = point(i-I,l-L,m-M,h-H,off)
                vw = bucket.setdefault(pt,[0,0])
                vw[side] += v*w
    return data

def coupled(bucket,midfactor,endfactor):
    bal = {p:midfactor*v-endfactor*w for p,(v,w) in bucket.items()
           if midfactor*v!=endfactor*w}
    neg = sorted((p for p,v in bal.items() if v<0),key=sum)
    if not neg:
        return True,0,None
    pos = sorted((p for p,v in bal.items() if v>0),key=sum,reverse=True)
    stock = {p:bal[p] for p in pos}
    for q in neg:
        need = -bal[q]
        for p in pos:
            if stock[p] and all(x<=y for x,y in zip(p,q)):
                a = min(need,stock[p])
                stock[p] -= a
                need -= a
                if not need:
                    break
        if need:
            break
    else:
        return True,0,None

    pts = neg+pos
    weights = [bal[p] for p in pts]
    allbits = (1<<len(pts))-1
    negbits = (1<<len(neg))-1
    def mask(j,b):
        return sum(1<<n for n,p in enumerate(pts) if p[j]<=b)
    ordinary = {allbits:()}
    for j in range(3):
        opts = [(mask(j,b),b) for b in sorted({p[j] for p in neg})]
        ordinary = {s&t:lim+(b,) for s,lim in ordinary.items() for t,b in opts
                    if s&t&negbits}

    # For a fixed parity of the difference of the two latent ut counts,
    # all interval ends lie on one step-two grid. An intersection has
    # at least n grid points iff, after shrinking each radius by n-1,
    # the radii are nonnegative and every pair of intervals intersects.
    # After shrinking, the four radius parities are still given by
    # center parities XOR one common bit. Any larger radius can be
    # capped once all three incident distance constraints are automatic.
    cp = (0,pts[0][3]%2,pts[0][4]%2,pts[0][5]%2)
    maxr = [max(p[e+3] for p in pts for e,pair in enumerate(edges) if i in pair)
            for i in range(4)]
    maxd = [max(p[e+3] for p in pts) for e in range(6)]
    masks = [[mask(e+3,b) for b in range(md+1)] for e,md in enumerate(maxd)]
    coupled_masks = {}
    for parity in (0,1):
        choices = [range(cp[i]^parity,maxr[i]+2,2) for i in range(4)]
        for R in product(*choices):
            s = allbits
            for e,(i,j) in enumerate(edges):
                s &= masks[e][min(R[i]+R[j],maxd[e])]
                if not s&negbits:
                    break
            else:
                coupled_masks.setdefault(s,R)
    checked = {}
    for s,R in coupled_masks.items():
        for t,lim in ordinary.items():
            b = s&t
            if not b&negbits or b in checked:
                continue
            checked[b] = True
            v = sum(w for j,w in enumerate(weights) if b>>j&1)
            if v<0:
                return False,len(checked),(lim,R,v)
    return True,len(checked),None

def check(case,deadline):
    N = sum(case[1:])
    table = layers(case)
    groups = masks = badstrong = badweak = 0
    first = None
    for k in range(1,N):
        data = buckets(table,k)
        for key,bucket in data.items():
            if groups%200==0 and monotonic()>deadline:
                return None
            groups += 1
            ok,b,ex = coupled(bucket,k*(N-k),(k+1)*(N-k+1))
            masks += b
            if not ok:
                badstrong += 1
                ok2,b,ex2 = coupled(bucket,1,1)
                masks += b
                badweak += not ok2
                if first is None or (not ok2 and first[-1] is None):
                    first = (k,key,ex,ex2)
        del data
    print("A,D,E",case,"groups,distinct fallback masks,strong/ordinary bad groups",
          groups,masks,badstrong,badweak,"first (k,combined loads,strong,ordinary)",
          first,flush=True)
    return badstrong,badweak

start = monotonic()
cases = [(1,1,1),(1,2,1),(1,1,2),(2,1,1),(1,2,2),(2,2,1),(2,1,2),
         (1,3,2),(0,4,3),(2,2,2),(2,1,3),(1,2,3),(3,2,1),(2,3,2),
         (1,3,3),(3,1,3),(1,4,3),(2,2,3)]
cert = []
for case in cases:
    if monotonic()-start>225:
        break
    ans = check(case,start+241)
    if ans is None:
        break
    if not ans[1]:
        cert.append((case,"binomial" if not ans[0] else "ordinary"))
print("All 02-rows at arbitrary independent B,C,F:",cert)
```
