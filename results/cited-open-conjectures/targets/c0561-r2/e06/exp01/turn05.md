```python
from itertools import permutations
from collections import Counter
import time
import numpy as np

# Fix the exceptional S and impose just one additional symmetry: a 5-cycle
# on its complement, fixing S pointwise. Do not prescribe missing traces,
# ranks, or symmetry on S. This includes every family whose pointwise
# stabilizer of S is transitive on its complement (by Cauchy's theorem).
start = time.monotonic()
S, ALL = 263, 511  # S = low three bits plus bit 8
weights = (252,224,189,144,84)
def rot(x):
    return ((x<<1)&31) | (x>>4)
def orb(x):
    v = {x}
    for _ in range(4):
        x = rot(x)
        v.add(x)
    return tuple(sorted(v))
orbs = sorted({orb(x) for x in range(32)})
def below(x,y):
    return (x&y)==x
types = []
for m in range(1,1<<len(orbs)):
    xs = tuple(sorted(x for j,o in enumerate(orbs) if m>>j&1 for x in o))
    if not any(x!=y and below(x,y) for x in xs for y in xs):
        types.append(xs)
K = len(types)
ok = [[not any(below(x,y) for x in a for y in b) for b in types] for a in types]
print("nonempty invariant outside-fiber types:",K,flush=True)

# A half has eight nonempty fibers, since S must be shattered. Conditions
# within each half are checked on all comparable tag patterns.
rows = []
def grow(p):
    r = len(p)
    if r==8:
        rows.append(tuple(p))
        return
    for v in range(K):
        if all(ok[u][v] for s,u in enumerate(p) if below(s,r)):
            grow(p+[v])
grow([])
bottom = [p for p in rows if 31 not in types[p[0]]]  # S^c absent
top = [p for p in rows if 0 not in types[p[7]]]      # S absent
print("half catalogs: all,bottom,top:",len(rows),len(bottom),len(top),flush=True)

# Quotient the bottom half only; retain ALL labeled top partners.
# Multiplication by 2 mod 5 normalizes the cycle and exchanges pentagons.
def mul(x):
    return sum(((x>>j)&1)<<(2*j%5) for j in range(5))
doub = [types.index(tuple(sorted(mul(x) for x in t))) for t in types]
maps = [tuple(sum(((r>>j)&1)<<p[j] for j in range(3)) for r in range(8))
        for p in permutations(range(3))]
seen = set()
reps = []
for p in bottom:
    if p in seen: continue
    orbit = {tuple(p[m[r]] for r in range(8)) for m in maps}
    orbit |= {tuple(doub[u] for u in q) for q in list(orbit)}
    reps.append((p,len(orbit)))
    seen.update(orbit)
assert len(seen)==len(bottom)
print("bottom-half orbits:",len(reps),flush=True)
del seen, rows, bottom

H = np.array(top,dtype=np.uint8)
L = np.array([p for p,n in reps],dtype=np.uint8)
def bitmap(bs):
    return int.from_bytes(np.packbits(bs,bitorder="little").tobytes(),"little")
compat = {}
ko = np.array(ok,dtype=bool)
for s in range(8):
    for v in range(K):
        a = np.ones(len(H),dtype=bool)
        for r in range(8):
            if below(s,r):
                a &= ko[v,H[:,r]]
        compat[s,v] = bitmap(a)
def partners(p):
    z = (1<<len(H))-1
    for s,v in enumerate(p):
        z &= compat[s,v]
    return z
partners_examined = sum(partners(p).bit_count() for p,n in reps)
total = sum(partners(p).bit_count()*n for p,n in reps)
print("compatible pairs (bottom quotiented, labeled):",partners_examined,total,flush=True)

# Compute trace masks for each half on each 8-core probe, one per rotation
# orbit. A tag-free probe is shattered by the union of the two trace masks;
# a probe with the split tag requires complete trace masks in both halves.
Y = [(s|(min(o)<<3),len(o)) for s in range(8) for o in orbs
     if (s.bit_count()+o[0].bit_count())<=4]
def subs(x):
    t = x
    while True:
        yield t
        if not t: break
        t = (t-1)&x
def catalog(F):
    miss = np.empty((len(F),len(Y)),dtype=np.uint16)
    mem = np.empty_like(miss,dtype=bool)
    cmem = np.empty_like(mem)
    for j,(y,_) in enumerate(Y):
        ix = {t:i for i,t in enumerate(subs(y))}
        acc = np.zeros(len(F),dtype=np.uint16)
        for r in range(8):
            table = np.array([sum(1<<ix[t] for t in {((x<<3)|r)&y for x in v})
                              for v in types],dtype=np.uint16)
            acc |= table[F[:,r]]
        miss[:,j] = ((1<<len(ix))-1)^acc
        mem[:,j] = np.array([(y>>3) in v for v in types])[F[:,y&7]]
        cy = 255^y
        cmem[:,j] = np.array([(cy>>3) in v for v in types])[F[:,cy&7]]
    size = np.array([len(v) for v in types],dtype=np.int16)[F].sum(axis=1)
    return miss,mem,cmem,size
hm,he,hc,hn = catalog(H)
lm,le,lc,ln = catalog(L)
ks = np.array([y.bit_count() for y,o in Y])
mult = np.array([o for y,o in Y],dtype=np.int32)
w0 = mult*np.array([weights[k] for k in ks],dtype=np.int32)
w1 = mult*np.array([weights[k+1] if k<4 else 0 for k in ks],dtype=np.int32)
i4,i3 = ks==4,ks==3
q4,q3 = mult[i4],mult[i3]
best = [None,None]
counts = [0,0]
work = 0

def rebuild(p,q):
    return sorted(((x<<3)|r|(tag<<8)) for tag,f in enumerate((p,q))
                  for r,v in enumerate(f) for x in types[v])
def direct(B):
    bs = set(B)
    assert len(B)==len(bs) and not any(x!=y and below(x,y) for x in B for y in B)
    sh = [s for s in range(512) if len({x&s for x in B})==1<<s.bit_count()]
    assert S in sh and S not in bs and (511^S) not in bs
    h = [sum(s.bit_count()==k for s in sh) for k in range(5)]
    t = sum(s.bit_count()==4 and s not in bs and (511^s) not in bs for s in sh)
    return sum(x*y for x,y in zip(weights,h))-252*len(B)-42*t,h,t
def record(k,j,idx,values,valid):
    if not valid.any(): return
    v = int(values[valid].min())
    if best[k] is None or v<best[k][0]:
        hidx = int(idx[np.flatnonzero(valid & (values==v))[0]])
        p,q = reps[j][0],top[hidx]
        B = rebuild(p,q)
        val,h,t = direct(B)
        assert v==val and (not k or h[4]<126)
        best[k]=(v,len(B),h,t,p,q)
        if v<0:
            print("COUNTEREXAMPLE TO CREDIT: nine-bit masks, size, h, t, scaled slack:",
                  B,len(B),h,t,v,flush=True)
            raise SystemExit

for j,(p,orbit_size) in enumerate(reps):
    bits = partners(p)
    if bits:
        idxall = np.flatnonzero(np.unpackbits(np.frombuffer(
            bits.to_bytes((bits.bit_length()+7)//8,"little"),dtype=np.uint8),
            bitorder="little"))
        for lo in range(0,len(idxall),2048):
            idx = idxall[lo:lo+2048]
            m = hm[idx]
            sh0 = (m & lm[j])==0
            sh1 = (m==0) & (lm[j]==0)
            t = ((sh0[:,i4] & ~le[j,i4] & ~hc[idx][:,i4]) @ q4 +
                 (sh1[:,i3] & ~lc[j,i3] & ~he[idx][:,i3]) @ q3)
            vals = sh0@w0 + sh1@w1 - 252*(ln[j]+hn[idx])-42*t
            missing = (sh0[:,i4]@q4 + sh1[:,i3]@q3)<126
            counts[0] += len(idx)*orbit_size
            counts[1] += int(np.count_nonzero(missing))*orbit_size
            work += len(idx)
            record(0,j,idx,vals,np.ones(len(idx),dtype=bool))
            record(1,j,idx,vals,missing)
    if time.monotonic()-start>265:
        print("PARTIAL: bottom orbits processed",j+1,"of",len(reps),flush=True)
        break
else:
    assert counts[0]==total and work==partners_examined
    print("EXHAUSTIVE for the fixed 5-cycle on the complement of exceptional S.",flush=True)
print("pairs evaluated, labeled counts [all,with missing four-trace]:",work,counts,
      "\nminima [scaled slack,size,h,t,bottom type indices,top type indices]:",best,
      "\nfiber types (outside masks, binary order):",types,flush=True)
```
