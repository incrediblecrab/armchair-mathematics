```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
from time import monotonic
import numpy as np

# Certify whole ranks by joining independently closed blocks. A block of b
# full buckets uses b+2 coordinates. Compute signatures for the unrestricted
# width-three pool on those coordinates, so the lemma also covers a terminal
# block, which can have three additional types.
start = monotonic()
def budget():
    if monotonic()-start > 268:
        print("Time cutoff; only already printed certificates count.", flush=True)
        raise SystemExit

W = 72
F = (1 << W)-1
ROW = (1 << (4*W))-1
P = (1,3,5,7)

def fields(indices):
    return sum(F << (i*W) for i in indices)
swaps = [(3*W, fields(i for i in range(16) if i&1 and not i&4)),
         (6*W, fields(i for i in range(16) if i&2 and not i&8))]
def transpose(x):
    for shift, mask in swaps:
        delta = (x ^ (x >> shift)) & mask
        x ^= delta | (delta << shift)
    return x

moves = []
for m in range(16):
    ps = [p for j,p in enumerate(P) if m>>j&1]
    trans = set()
    for xs in product(range(4),repeat=len(ps)):
        ell = sum(xs)
        h = sum(x for p,x in zip(ps,xs) if p&2)%4
        c = sum(x for p,x in zip(ps,xs) if p&4)%4
        trans.add((4*((-ell)%4)+h,c,ell))
    moves.append(sorted(trans))

# Every actual profile contains a retained profile at the same cardinality.
# If the antichain gets large, intersections preserve that one-sided claim.
def thin(raw):
    if len(raw)<2:
        return list(raw)
    kept, spill = [], defaultdict(list)
    for p in sorted(raw,key=lambda v:(v.bit_count(),v)):
        if any((p&q)==q for q in kept):
            continue
        if len(kept)<200:
            kept.append(p)
        else:
            spill[p&F].append(p)
    stride = max(1,(sum(map(len,spill.values()))+191)//192)
    for group in spill.values():
        group.sort()
        for i in range(0,len(group),stride):
            z = group[i]
            for p in group[i+1:i+stride]:
                z &= p
            kept.append(z)
    return tuple(set(kept))

@lru_cache(None)
def half(h):
    if h==0:
        return ((1,),)
    old = half(h-1)
    out = [set() for _ in range(len(old)+4)]
    for k,layer in enumerate(old):
        budget()
        for p in layer:
            rows = [(p>>(4*a*W))&ROW for a in range(4)]
            rot = [((s<<(j*W))&ROW)|(s>>((4-j)*W))
                   for s in rows for j in range(4)]
            for m,trans in enumerate(moves):
                z = [0]*4
                for j,c,ell in trans:
                    z[c] |= rot[j]<<ell
                out[k+m.bit_count()].add(transpose(sum(s<<(4*c*W) for c,s in enumerate(z))))
    return tuple(thin(layer) for layer in out)

@lru_cache(None)
def extended(h,extras):
    if not extras:
        return half(h)
    old = extended(h,extras[:-1])
    a,b = extras[-1]
    out = [set() for _ in range(len(old)+1)]
    for k,layer in enumerate(old):
        budget()
        out[k].update(layer)
        for p in layer:
            v = p
            for i,j in product(range(4),repeat=2):
                cell = (p>>((4*i+j)*W))&F
                for x in (1,2,3):
                    dst = 4*((i+x*a)%4)+(j+x*b)%4
                    v |= cell<<(dst*W+x)
            out[k+1].add(v)
    return tuple(thin(s) for s in out)

@lru_cache(120000)
def fours(cell,rem):
    cell >>= rem
    ans = 0
    j = 0
    while cell:
        ans |= (cell&1)<<j
        j += 1
        cell >>= 4
    return ans

def encoded(D,right):
    # For each of 16 separator residues split lengths by their residue.
    # After matching, the lengths in units of four simply add.
    rows = []
    cuts = [0]
    for layer in D:
        for p in layer:
            v = []
            for a,b in product(range(4),repeat=2):
                pos = (4*((-b)%4)+(-a)%4) if right else 4*a+b
                cell = (p>>(W*pos))&F
                for c in range(4):
                    word = fours(cell,(-c)%4 if right else c)
                    v.append(word << int(right and c!=0))
            rows.append(v)
        cuts.append(len(rows))
    ar = np.asarray(rows,dtype=np.uint32)
    words,ids = np.unique(ar,return_inverse=True)
    ids = ids.reshape(ar.shape).astype(np.int32)
    return words,[ids[a:b] for a,b in zip(cuts,cuts[1:])]

def minimal(xs):
    front = []
    for x in sorted(xs,key=lambda s:(s.bit_count(),s)):
        if not any((x&y)==y for y in front):
            front.append(x)
    return tuple(front)

def block(b):
    h,j = b//2,b-b//2
    if h==j:
        L = extended(h,((1,0),))
        R = extended(j,((1,0),(1,1)))
    else:
        L = extended(h,((1,0),(0,1),(1,1)))
        R = half(j)
    wx,X = encoded(L,False)
    wy,Y = encoded(R,True)
    mult = np.zeros((len(wx),len(wy)),dtype=np.uint32)
    for i,word in enumerate(wx):
        w = int(word)
        while w:
            bit = w&-w
            mult[i] |= wy << (bit.bit_length()-1)
            w ^= bit
    d = b+2
    out = [set() for _ in range(4*b+4)]
    for k,A in enumerate(X):
        for j,B in enumerate(Y):
            budget()
            if k+j<=d+1:
                out[k+j].add(1)
                continue
            for t in range(0,len(A),64):
                a = A[t:t+64]
                sig = np.zeros((len(a),len(B)),np.uint32)
                for c in range(64):
                    sig |= mult[a[:,c,None],B[None,:,c]]
                out[k+j].update(map(int,np.unique(sig)))
    # An additional exact lower bound on the maximum attainable length:
    # the complement of a longest zero is zero-sum free, hence has length
    # at most 3(d+1) by Olson. A length-four zero would need four copies
    # of one binary type, so any nonempty zero has length at least eight.
    fronts = []
    for k,raw in enumerate(out):
        bound = max(0,(3*(k-d-1)+3)//4)
        safe = set()
        for s in minimal(raw):
            assert s&1
            if s.bit_length()-1>=bound:
                safe.add(s)
            else:
                safe.update(s|(1<<t) for t in range(max(2,bound),3*k//4+1))
        assert safe
        fronts.append(minimal(safe))
    print("full buckets",b,"coordinates",d,"max(k - guaranteed max length/4)",
          max(k-min(s.bit_length()-1 for s in f) for k,f in enumerate(fronts)),
          "seconds",round(monotonic()-start,1),flush=True)
    return fronts

@lru_cache(150000)
def mink(x,y):
    if x.bit_count()>y.bit_count():
        x,y = y,x
    z = 0
    while x:
        bit = x&-x
        z |= y<<(bit.bit_length()-1)
        x ^= bit
    return z

lib = {}
def certify(r,layout):
    n = (7*r-5)//3
    assert sum(layout)+2==r-1
    caps = [4*b for b in layout]
    caps[-1] += 3
    D = {0:(1,)}
    mask = (1<<(r+1))-1
    for ix,(b,cap) in enumerate(zip(layout,caps)):
        remain = sum(caps[ix+1:])
        out = defaultdict(set)
        for k,fs in D.items():
            budget()
            for j in range(max(0,n-k-remain),min(n-k,cap)+1):
                dest = out[k+j]
                for x in fs:
                    for y in lib[b][j]:
                        dest.add(mink(x,y)&mask)
        D = {}
        for k,raw in out.items():
            f = minimal(raw)
            if len(f)>80:
                # Downward approximation, never a false positive.
                gs = defaultdict(list)
                for s in f:
                    gs[s.bit_length()].append(s)
                f = []
                for group in gs.values():
                    s = group[0]
                    for v in group[1:]:
                        s &= v
                    f.append(s)
            D[k] = f
    return all(s>>r&1 for s in D[n])

seen = set()
proven = {11}
for b in (6,7,8,9):
    lib[b] = block(b)
    for r in range(17,72,6):
        if r in proven:
            continue
        t = r-3
        nb = (t+b-1)//b
        lo,extra = divmod(t,nb)
        if lo<6:
            continue
        layout = (lo,)*(nb-extra)+(lo+1,)*extra
        if (r,layout) in seen:
            continue
        seen.add((r,layout))
        ok = certify(r,layout)
        if ok:
            proven.add(r)
        print("r",r,"layout",layout,"EVERY support has a high-only zero" if ok
              else "partition certificate inconclusive",flush=True)
print("All-support high-only certificates, including previous rank 11:",sorted(proven))
```
