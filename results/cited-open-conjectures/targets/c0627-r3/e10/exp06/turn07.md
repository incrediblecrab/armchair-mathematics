```python
from itertools import combinations
from functools import lru_cache, reduce
from operator import xor
from random import Random
from math import comb
import numpy as np

# Compress the graph exclusion into a small list of checkable triples of
# 14-sets. Include a fourth bucket for indices unused by the three sets.
raw = [0,9,26,35,44,53,62,23,8,1,34,27,52,45,22,63]
def pack(v):
    return sum((a%4) << (2*j) for j,a in enumerate(v))
def digits(g,d=6):
    return tuple((g >> (2*j)) & 3 for j in range(d))
def add(x,y):
    return x ^ y ^ ((x & y & 0x555)<<1)
def sub(x,y):
    return x ^ y ^ (((~x) & y & 0x555)<<1)

body = [pack([(v>>j)&1 for j in range(6)]) for v in raw for _ in range(3)]
ALL = (1<<4096)-1
@lru_cache(None)
def ops(g):
    out = []
    for j,a in enumerate(digits(g)):
        if a:
            z = 4**j
            lo = ((1<<((4-a)*z))-1)*(ALL//((1<<(4*z))-1))
            out.append((lo,ALL^lo,a*z,(4-a)*z))
    return out
def shift(x,op):
    for lo,hi,f,b in op:
        x = ((x&lo)<<f) | ((x&hi)>>b)
    return x
def pick(seq,y):
    hist = [[1]+[0]*14]
    for pos,u in enumerate(seq,1):
        p = hist[-1]
        q = p.copy()
        for k in range(min(14,pos),0,-1):
            q[k] |= shift(p[k-1],ops(body[u]))
        hist.append(q)
        if not ((q[14]>>y)&1):
            continue
        w,k = 0,14
        for t in range(pos,0,-1):
            if (hist[t-1][k]>>y)&1:
                continue
            i = seq[t-1]
            w |= 1<<i
            y,k = sub(y,body[i]),k-1
        assert y == k == 0
        return w

cases = [(a,b) for a in range(16) for b in range(a,17)]
full = (1<<len(cases))-1
def coverage(ws):
    masks = list(ws)+[((1<<48)-1)^reduce(xor,ws)]
    cnt = [[((w>>(3*a))&7).bit_count() for a in range(16)] for w in masks]
    return sum(1<<i for i,(a,b) in enumerate(cases) if
               (cnt[3][a]>0 if b==16 else
                any(c[a] and c[b] and (a!=b or c[a]>=2) for c in cnt)))

rng = Random(49628)
hexads = [ss for ss in combinations(range(16),6) if reduce(xor,(raw[s] for s in ss))==0]
templates = []
for rep in range(2):
    for ss in hexads:
        seq = [i for i in range(48) if not (i%3==0 and i//3 in ss)]
        y = reduce(add,(body[i] for i in seq),0)
        assert add(y,y)==0
        rng.shuffle(seq)
        a = pick(seq,y)
        if a is None:
            continue
        b = pick([i for i in seq if not (a>>i)&1],y)
        if b is None:
            continue
        c = sum(1<<i for i in seq)^a^b
        ws = (a,b,c)
        assert not (a&b or a&c or b&c)
        for w in ws:
            assert w.bit_count()==14 and reduce(add,(g for i,g in enumerate(body) if w>>i&1),0)==y
        templates.append((coverage(ws),ws,y))
assert reduce(int.__or__,(x for x,w,y in templates),0)==full
chosen = []
covered = 0
while covered!=full:
    t = max(templates,key=lambda t:(t[0]&~covered).bit_count())
    chosen.append(t)
    covered |= t[0]
if len(chosen)>3:
    for i,(x,_,_) in enumerate(templates):
        found = False
        for j in range(i):
            missing = full & ~(x|templates[j][0])
            # At most six marked-singleton cases can be covered per template.
            if sum((missing>>k)&1 for k,(_,b) in enumerate(cases) if b==16)>6:
                continue
            for k,t in enumerate(templates):
                if not (missing & ~t[0]):
                    chosen = [templates[i],templates[j],t]
                    found = True
                    break
            if found:
                break
        if found:
            break
print("compact graph certificate, cases",len(cases),"templates",len(chosen))
covered = 0
for x,ws,y in chosen:
    print("hex masks",*[hex(w) for w in ws],"common sum",digits(y),"new cases",(x&~covered).bit_count())
    covered |= x
assert covered==full

# For doubled seeds, quantify the uniform 6-addition bound. Rest-layer
# coefficients count disjoint indexed left/right witness pairs for EACH
# switch separately. We only need one height-changing switch per target.
def vertex(a):
    return 0 if a==0 else 4**(a-1)
seed = [vertex(s%4)+64*vertex(s//4) for s in range(16) for _ in range(2)]
def layers(gs,K,d):
    p = np.zeros((K+1,)+(4,)*d,dtype=np.int64)
    p[(0,)*(d+1)] = 1
    for i,g in enumerate(gs):
        k = min(i+1,K)
        p[1:k+1] += np.roll(p[:k],digits(g,d)[::-1],axis=tuple(range(1,d+1)))
    assert int(p[K].sum())==comb(len(gs),K)
    return p
def moved(p,g):
    return np.roll(p,digits(g)[::-1],axis=tuple(range(6))).ravel()
def put(p,w):
    while w:
        j = w.bit_length()-1
        if j not in p:
            p[j] = w
            break
        w ^= p[j]
def even(n,b,j):
    return sum(comb(b,x)*comb(n-b,j-x) for x in range(0,j+1,2))
for a,b in [(0,1),(0,2),(0,10)]:
    U = [i for i in range(32) if i not in (a,b)]
    um = sum(1<<i for i in U)
    ab = add(seed[a],seed[b])
    top = 23 if a//2==b//2 else 24
    f = layers([seed[i] for i in U],10,6)
    amin = {t:int((f[t].ravel()+moved(f[t-2],ab)).min()) for t in (9,10)}
    at = [[i for i in U if i//2==s] for s in range(16)]
    sw = [(z[:1],z[1:]) for z in at if len(z)==2]
    for l,r in combinations(range(4),2):
        for v,w in combinations(range(4),2):
            ss = [l+4*v,r+4*w,l+4*w,r+4*v]
            if all(at[s] for s in ss):
                z = [at[s][0] for s in ss]
                sw.append((z[:2],z[2:]))
    weights,masks = [],[]
    for L,R in sw:
        w = sum(1<<i for i in L+R)
        g = reduce(add,(seed[i] for i in L),0)
        assert g==reduce(add,(seed[i] for i in R),0)
        k = 10-len(L)
        f = layers([seed[i] for i in U if not (w>>i)&1],k,6)
        weights.append(moved(f[k],g)+moved(f[k-2],add(g,ab)))
        masks.append(w)
    weights = np.array(weights)
    order = np.argsort(weights,axis=0)[::-1]
    bottleneck = []
    for y in range(4096):
        piv = {}
        put(piv,um)
        for j in order[:,y]:
            put(piv,masks[j])
            if len(piv)==top:
                bottleneck.append(int(weights[j,y]))
                break
    assert len(bottleneck)==4096 and min(bottleneck)>0 and min(amin.values())>0
    m = min(bottleneck)
    print("marks",(a,b),"min horizontal deletion counts at 9,10:",(amin[9],amin[10]),
          "minimum uniform rank bottleneck at 10:",m)
    for n in (6,17):
        af = min(sum(amin[4+j]*even(n,num,j) for j in (5,6)) for num in range(n+1))
        print("even additions",n,"uniform N28 lower bounds affine/nonaffine",af,m*comb(n,6))
    # Enumerate every even-height sixth addition to the explicit five-term survivor.
    five = [986,3290,3866,4037,4058]
    obj = [g+4096*({a:1,b:3}.get(i,0)) for i,g in enumerate(seed)]+[8192+g for g in five]
    f = layers(obj,28,7)
    assert int(f[28].flat[0])==0
    scores = [(int(f[27].flat[sub(0,g)+4096*h]),g,h) for h in (0,2) for g in range(4096)]
    best = min(scores)
    assert best[0]==int(layers(obj+[best[1]+4096*best[2]],28,7)[28].flat[0])
    print("all 8192 even sixth additions: min/max N28",best[0],max(s[0] for s in scores),
          "argmin count",sum(v==best[0] for v,g,h in scores),"first argmin (horizontal,height)",best[1:])
```
