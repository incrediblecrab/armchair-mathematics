```python
from itertools import product, combinations
from collections import Counter, defaultdict

reps = [
    (5,32,0,36,192,0,0), (5,32,0,66,192,0,0),
    (5,32,24,36,0,0,0), (5,32,24,66,0,0,0),
    (33,2,0,12,160,0,0), (33,2,0,192,160,0,0),
    (33,2,20,12,0,0), (33,2,20,192,0,0,0) if False else (33,2,20,192,0,0,0)
]
def rot(m,j,n):
    j %= n
    return ((m << j) | (m >> (n-j))) & ((1 << n)-1)

def row(masks, diam, j):
    return sum(rot(m,j,16) << (16*d) for d,m in enumerate(masks)) | (rot(diam,j,8) << 112)

def edges(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a

ends = []
for k in range(120):
    d,i = divmod(k,16)
    ends.append((i,(i+d+1)%16))

def add_sign_row(R, state):
    rows, basis, n = state
    adj = [[] for _ in range(16)]
    flag = {}
    for e in edges(R):
        a,b = ends[e]
        adj[a].append((b,e))
        adj[b].append((a,e))
    assert all(len(l)==2 for l in adj)
    for x in range(16):
        y,e = min(adj[x])
        if e in flag: continue
        n += 1
        a,b = x,y
        while True:
            flag[e] = (1<<n) | int(a>b)
            if b==x: break
            (c,f),(v,g) = adj[b]
            a,b,e = (b,c,f) if c!=a else (b,v,g)
    for S,old in rows:
        inter = R&S
        assert inter.bit_count()==2
        eq = 1
        for e in edges(inter):
            eq ^= flag[e]^old[e]
        while eq>1:
            p=eq.bit_length()
            if p not in basis:
                basis[p]=eq
                break
            eq ^= basis[p]
        if eq==1: return None
    rows.append((R,flag))
    return rows,basis,n

# For the mandatory distance-2 full seed, normalize diameter starts to 0,2.
# Weight the eight diameter columns by (+,-,+,-,+,-,+,-).
# Their Gram product with any nondiameter column is zero, since every
# distinct column pair occurs twice. At step d and start 0 this yields
# 1+(-1)^d + 2*h[d] + 2*b[d] = 0. Other full seeds contribute zero.
diam = 5
targetdeg = sum((2 if i in (0,2) else 4) << (4*i) for i in range(8))
targetcorr = sum((4-2*(diam&rot(diam,j,8)).bit_count()) << (4*(j-1))
                 for j in range(1,5))

# Precompute projected degrees and half-turn-summed self correlations.
data = {}
for d in range(1,8):
    for m in range(256):
        deg = sum((1 << (4*i)) + (1 << (4*((i+d)%8))) for i in edges(m))
        corr = sum((m&rot(m,j,8)).bit_count() << (4*(j-1)) for j in range(1,5))
        data[d,m] = deg,corr

def triples(n):
    return [(x,y,n-x-y) for x in range(n+1) for y in range(n+1-x)]

def search(short):
    h = [(m&85).bit_count()-(m&170).bit_count() for m in short]
    b = [-int(d%2==0)-h[d-1] for d in range(1,8)]
    H = [d for d,m in enumerate(short,1) if m.bit_count()==2]
    Z = [d for d,m in enumerate(short,1) if m==0]
    active = [2]+H
    shortrot = [[rot(m,j,8) for j in range(8)] for m in short]
    needshort = tuple(2-(diam & rot(17,j,8)).bit_count() for j in range(8))
    # Three bits per shift, since the seven active edges contribute at most seven.
    packedshort = sum(n << (3*j) for j,n in enumerate(needshort))
    opts = defaultdict(list)
    for d in range(1,8):
        for m in range(256):
            if (m&85).bit_count()-(m&170).bit_count()!=b[d-1]: continue
            deg,corr = data[d,m]
            sh = sum((m&t).bit_count() << (3*j) for j,t in enumerate(shortrot[d-1]))
            opts[d,m.bit_count()].append((m,deg,corr,sh))
    fixed = 65535 << 16
    base = ([],{},0)
    for R in [fixed]+[row([m*257 for m in short],17,j) for j in range(8)]:
        base=add_sign_row(R,base)
        assert base is not None
    ct=Counter()
    survivors=[]
    inactive_cache={}
    for ht,zt in product(triples(5),triples(7)):
        counts = dict(zip(active+Z,(2,)+ht+zt))
        if sum(v*v for v in counts.values())!=38: continue
        if sum(counts[d] for d in (1,3,5,7))%2: continue
        if any(not opts[d,c] for d,c in counts.items()): continue
        ct['profiles']+=1
        if zt not in inactive_cache:
            bucket=defaultdict(list)
            for x in product(*(opts[d,counts[d]] for d in Z)):
                dg=sum(t[1] for t in x)
                co=sum(t[2] for t in x)
                bucket[dg,co].append(tuple(t[0] for t in x))
            inactive_cache[zt]=bucket
        bucket=inactive_cache[zt]
        for x in product(*(opts[d,counts[d]] for d in active)):
            if sum(t[3] for t in x)!=packedshort: continue
            key=(targetdeg-sum(t[1] for t in x),targetcorr-sum(t[2] for t in x))
            for z in bucket.get(key,()):
                masks=dict(zip(active+Z,tuple(t[0] for t in x)+z))
                ct['projected']+=1
                ee=[(d,i) for d in range(1,8) for i in edges(masks[d])]
                assert len(ee)==14
                # Choose a lift for each projected edge; half-turn fixes the
                # diameter pair and exchanges both choices of the first edge.
                deg=[int(i%8 in (0,2)) for i in range(16)]
                M=[0]*7
                def lift(k):
                    if k==len(ee):
                        assert deg==[2]*16
                        ct['two-factors']+=1
                        R=row(M,diam,0)
                        orb=[row(M,diam,j) for j in range(16)]
                        if any((R&S).bit_count()!=2 for S in orb[1:]): return
                        assert all((S&T).bit_count()==2 for S in orb for T,_ in base[0])
                        ct['unsigned-orbits']+=1
                        st=(base[0].copy(),base[1].copy(),base[2])
                        for S in orb:
                            st=add_sign_row(S,st)
                            if st is None: return
                        ct['signed-orbits']+=1
                        survivors.append(tuple(M))
                        return
                    d,i=ee[k]
                    for a in ((i,i+8) if k else (i,)):
                        v=(a+d)%16
                        if deg[a]==2 or deg[v]==2: continue
                        deg[a]+=1; deg[v]+=1; M[d-1]^=1<<a
                        lift(k+1)
                        deg[a]-=1; deg[v]-=1; M[d-1]^=1<<a
                lift(0)
    print(short,"forced start imbalances",b,"counts",dict(ct),
          "first signed seed",survivors[:1],flush=True)

for short in reps:
    search(short)
```
