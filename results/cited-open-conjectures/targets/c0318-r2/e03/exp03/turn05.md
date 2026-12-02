```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from random import Random
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

start = monotonic()
K, B = 16796, 1292
ch = [(i,j) for i in range(13) for j in range(i+2,13) if (i,j)!=(0,12)]
bit = {e:1<<k for k,e in enumerate(ch)}
ear = [bit[tuple(sorted(((i-1)%13,(i+1)%13)))] for i in range(13)]
@cache
def tri(i,j):
    if j-i<=2: return ((),)
    return tuple(l+r+(((i,k),) if k-i>1 else ())+(((k,j),) if j-k>1 else ())
                 for k in range(i+1,j) for l in tri(i,k) for r in tri(k,j))
piv = {}
for U in tri(0,11):
    D = sorted([1,11]+[j for i,j in U if not i])
    d = sum(1<<j for j in D)
    q = sum(bit[i+1,j+1] for i,j in U if i)
    for x in D:
        t = q | sum(bit[1,j+1] for j in D if 1<j<=x) | sum(bit[0,j+1] for j in D if x<=j<11)
        assert t not in piv
        piv[t] = q,d,x
assert len(piv)==58786
def meet(t,u):
    q,d,x = piv[t]
    p,e,y = piv[u]
    h = d&e
    v = h&~2
    return bool(q&p or min(x,y)>=(v&-v).bit_length()-1 or max(x,y)<=(h&~(1<<11)).bit_length()-1)
rb = [bit[tuple(sorted(((i+1)%13,(j+1)%13)))] for i,j in ch]
def rot(t):
    z = 0
    while t:
        b = t&-t
        z |= rb[b.bit_length()-1]
        t ^= b
    return z
def rm(m,r): return ((m<<r)|(m>>(13-r)))&8191

res = {}
for t in piv:
    m = sum(1<<i for i,b in enumerate(ear) if b&t)
    if m.bit_count()>=3: res[t] = m
shapes = sorted({min(rm(m,r) for r in range(13)) for m in set(res.values())})
sid = {m:i for i,m in enumerate(shapes)}
orient = []
group = [[] for _ in shapes]
for t,m in sorted(res.items()):
    if m not in sid: continue
    a = [t]
    for _ in range(12): a.append(rot(a[-1]))
    assert len(set(a))==13 and rot(a[-1])==t
    group[sid[m]].append(len(orient))
    orient.append(a)
assert {t for a in orient for t in a}==set(res) and len(res)==13*4266

items = [(s,r,rm(m,r)) for s,m in enumerate(shapes) for r in range(13)]
tpl = defaultdict(list)
def visit(ss,rr,mask,first):
    tpl[ss].append(rr)
    if 13-mask.bit_count()<3: return
    for j in range(first,len(items)):
        s,r,m = items[j]
        if not m&mask: visit(ss+(s,),rr+(r,),mask|m,j+1)
for s,m in enumerate(shapes): visit((s,),(0,),m,13*s)
keys = sorted(tpl)
I,J = [],[]
for j,key in enumerate(keys):
    for i in key: I.append(i); J.append(j)
A = csc_matrix((np.ones(len(I)),(I,J)),shape=(len(shapes),len(keys)))
rng = Random(86001)
buckets = [g.copy() for g in group]
packs, blocked = [],set()
def choose(k):
    for attempt in range(90):
        rr = rng.choice(tpl[k])
        used, chosen, indexes = 0, [], []
        for s,r in zip(k,rr):
            if not buckets[s]: break
            j = rng.randrange(len(buckets[s]))
            o = buckets[s][j]
            t = orient[o][r]
            if t&used or (s,j) in indexes: break
            used |= t
            chosen.append((o,r))
            indexes.append((s,j))
        else:
            for s,j in sorted(indexes,reverse=True): buckets[s].pop(j)
            return chosen
    return None
for phase in range(75):
    c = list(map(len,buckets))
    if not sum(c) or len(packs)+sum(c)<=B: break
    ids = [j for j,k in enumerate(keys) if j not in blocked and
           all(c[s]>=k.count(s) for s in set(k))]
    obj = [1+0.0005*rng.random() for j in ids]
    lp = linprog(obj,A_eq=A[:,ids],b_eq=c,bounds=(0,None),method="highs")
    assert lp.success
    active = [(ids[i],int(z+1e-7)) for i,z in enumerate(lp.x) if z>=1-1e-7]
    if not active:
        i = max(range(len(ids)),key=lambda i:lp.x[i])
        active = [(ids[i],1)]
    rng.shuffle(active)
    active.sort(key=lambda jz:-len(keys[jz[0]]))
    for j,amount in active:
        for _ in range(amount):
            p = choose(keys[j])
            if p is None:
                blocked.add(j)
                break
            packs.append(p)
packs.extend([(o,0)] for g in buckets for o in g)
packs.sort(key=lambda p:-len(p))
rest = sorted(o for p in packs[B:] for o,r in p)
bins = [tuple(orient[o][(i+r)%13] for o,i in p) for p in packs for r in range(13)]
M = len(bins)
assert sorted(t for p in bins for t in p)==sorted(res)
assert all(not(t&u) and not meet(t,u) for p in bins for j,t in enumerate(p) for u in p[:j])
assert {t for p in bins[K:] for t in p}=={t for o in rest for t in orient[o]}
print("no-exception bins",K,"full initial bins",M,"exception orbits",len(rest),flush=True)

# Condition ALL initial bins, including the surplus. Instead of insisting
# particular pivots enter particular primary bins, empty any convenient
# donor bin into distinct, previously untouched recipients.
layers = max(map(len,bins))
width = (M+7)//8
tab = [[bytearray(width) for _ in ch] for _ in range(layers)]
for j,p in enumerate(bins):
    for k,t in enumerate(p):
        while t:
            b = t&-t
            tab[k][b.bit_length()-1][j//8] |= 1<<(j%8)
            t ^= b
tab = [[int.from_bytes(b,'little') for b in a] for a in tab]
def hits(u,a):
    v = 0
    while u:
        b = u&-u
        v |= a[b.bit_length()-1]
        u ^= b
    return v
full = (1<<M)-1
def mask(js):
    a = bytearray(width)
    for j in js: a[j//8] |= 1<<(j%8)
    return int.from_bytes(a,'little')
def condition(t):
    filt = [tuple(u for u in p if u&t) for p in bins]
    bysize = [[] for _ in range(layers+1)]
    for j,p in enumerate(filt): bysize[len(p)].append(j)
    sm = [mask(ids) for ids in bysize]
    live = M-len(bysize[0])
    h = [hits(t,layer) for layer in tab]
    condtab = []
    for e in range(len(ch)):
        a = 0
        for k in range(layers): a |= h[k]&tab[k][e]
        condtab.append(a)
    free = full^sm[0]
    touched = bytearray(M)
    opts, moves = {},[]
    for allow_single in (False,True):
        for size in range(1,layers+1):
            if live<=K: break
            for j in bysize[size]:
                if live<=K: break
                if touched[j]: continue
                choices = []
                for u in filt[j]:
                    if u not in opts: opts[u] = full^hits(u,condtab)
                    v = opts[u]&free
                    if not allow_single: v &= ~sm[1]
                    if not v: break
                    choices.append((v,u))
                else:
                    if len(choices)>1: choices.sort(key=lambda vu:vu[0].bit_count())
                    taken, dest = 0,[]
                    for v,u in choices:
                        v &= ~taken
                        if not v: break
                        w = v&~sm[1]
                        if not w: w = v
                        b = w&-w
                        taken |= b
                        dest.append((u,b.bit_length()-1))
                    else:
                        assert all(i!=j and not touched[i] for u,i in dest)
                        touched[j] = 1
                        for u,i in dest: touched[i] = 1
                        free &= ~(taken|(1<<j))
                        moves.append((j,dest))
                        live -= 1
    # Replay the certificate from the filtered partition; independently
    # check every moved chord set and compare the complete conditional pool.
    final = list(filt)
    digest = sha256(t.to_bytes(9,'little'))
    for j,dest in moves:
        assert set(final[j])=={u for u,i in dest}
        final[j] = ()
        digest.update(j.to_bytes(2,'little'))
        for u,i in dest:
            assert all(not(u&v) and not meet(u,v) for v in final[i])
            final[i] += (u,)
            digest.update(u.to_bytes(9,'little')+i.to_bytes(2,'little'))
    assert sum(map(bool,final))==live
    assert {u for p in final for u in p}=={u for u in res if u&t}
    return live, len(moves), list(map(len,bysize)), digest.digest()

fails, counts, moves = [],[],[]
cert = sha256()
for pos,o in enumerate(rest):
    if monotonic()-start>260: break
    t = orient[o][0]
    live, num, profile, dg = condition(t)
    cert.update(dg)
    counts.append(live)
    moves.append(num)
    if live>K:
        fails.append((o,hex(t),live,profile))
    if pos%20==0:
        print("anchor",pos+1,"conditional bins",live,"initial size profile",profile,
              "failures so far",len(fails),"seconds",round(monotonic()-start,1),flush=True)
print("certified residual conditional branches",len(counts)-len(fails),"tested",len(counts),
      "required",len(rest),"max bins",max(counts),"donor moves range",(min(moves),max(moves)),
      "digest",cert.hexdigest(),"first failures",fails[:5],flush=True)
print("entire no-two-ear branch proved:",len(counts)==len(rest) and not fails)
```
