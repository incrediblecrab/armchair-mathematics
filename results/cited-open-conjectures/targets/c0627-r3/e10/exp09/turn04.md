```python
import itertools, time, functools, random
from collections import Counter
import numpy as np
start = time.monotonic()

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def add(a,b):
    return a ^ b ^ (((a & b) & 85) << 1)
def neg(a):
    return a ^ ((a & 85) << 1)
X = [sum(((x>>i)&1)<<(2*i) for i in range(4)) for x in range(16)]
P = [3**i for i in range(16)]
prof = [tuple(i//p%3 for p in P[:8]) for i in range(6561)]
pa,pb = [],[]
for pi in itertools.permutations(range(4)):
    for t in range(16):
        w = [P[t ^ sum(((x>>i)&1)<<pi[i] for i in range(4))] for x in range(16)]
        pa.append(w[:8]); pb.append(w[8:])
pp = np.array(prof,dtype=np.int32)
oa = (pp @ np.array(pa,dtype=np.int32).T).copy(order="C")
ob = (pp @ np.array(pb,dtype=np.int32).T).copy(order="C")
def orbit(c):
    b,a = divmod(c,6561)
    return oa[a]+ob[b]
full = (1<<256)-1
full3 = (1<<64)-1
mask = [[sum(1<<v for v in range(256) if ((v>>(2*i))&3)<4-u)
         for u in range(4)] for i in range(4)]
def shift(s,a):
    if s in (0,full) or not a: return s
    for i in range(4):
        u=(a>>(2*i))&3
        if u:
            m=mask[i][u]
            s=((s&m)<<(u<<(2*i))) | ((s&(full^m))>>((4-u)<<(2*i)))
    return s
revtab = [[sum(1<<neg(i*8+j) for j in range(8) if b>>j&1) for b in range(256)]
          for i in range(32)]
@functools.lru_cache(120000)
def rev(s):
    if s in (0,full): return s
    r=0
    for t in revtab:
        r |= t[s&255]; s >>= 8
        if not s: break
    return r
@functools.lru_cache(150000)
def mink(s,t):
    if not s or not t: return 0
    if s.bit_count()+t.bit_count()>64: return full3
    if s.bit_count()>t.bit_count(): s,t=t,s
    r=0
    for h in bits(s):
        r |= shift(t,h)
        if r==full3: break
    return r
half=[]
for pr in prof:
    D=[1]
    for x,c in zip(X,pr):
        for _ in range(c):
            D.append(0)
            for k in range(len(D)-1,0,-1): D[k] |= shift(D[k-1],x)
    half.append(D)
kernels=set()
for a in range(256):
    if not a&85: continue
    for b in range(a+1,256):
        if not b&85 or (a&85)==(b&85): continue
        kernels.add(sum(1<<add(u,v) for u in (0,a,add(a,a),neg(a))
                        for v in (0,b,add(b,b),neg(b))))
kernels=sorted(kernels)
def hasK(c):
    return bool(c&1) and any(c&g==g for g in kernels)

# On s selected residual positions the indicator of zero vertical sum
# has Boolean degree <=6 over F2: the low bit of each coordinate is
# linear and its high bit quadratic. The product of their four
# zero-bit indicators has degree <=1+2+1+2. Its value at 0 is 1.
# To certify a target, interpolate P of degree <=s-7, P(0)=1,
# vanishing on all other masks that could be vertical zeros but would
# fail to reach the target. Then sum(P*f) cannot equal 1 modulo 2.
@functools.lru_cache(None)
def evaluations(s):
    mons=[m for m in range(1,1<<s) if m.bit_count()<=s-7]
    T=[0]*(1<<s)
    for i,m in enumerate(mons): T[m]=1<<(i+1)
    for i in range(s):
        for v in range(1<<s):
            if v>>i&1: T[v] ^= T[v^(1<<i)]
    return T
def test(code,n):
    b,a=divmod(code,6561)
    F,G=half[a],half[b]
    @functools.lru_cache(None)
    def layer(k):
        if not 0<=k<=n: return 0
        out=0
        for r in range(4):
            s=0
            for j in range(r,min(k,len(G)-1)+1,4):
                if k-j<len(F):
                    s |= mink(F[k-j],G[j])
                    if s==full3: break
            out |= s<<(64*r)
        return out
    ks=(8,12,16)
    cover=[layer(k)|rev(layer(32-k)) for k in ks]
    if hasK(cover[0]&cover[1]&cover[2]): return "flat/complement"
    R=[x for x,c in zip(X,prof[a]+prof[b]) for _ in range(2-c)]
    # Count the actual flat terms, so every residual label is nonzero.
    # B and R both have total vertical sum zero.
    @functools.lru_cache(None)
    def extra(d,h):
        return tuple(shift(layer(k-d),h)|shift(rev(layer(32-k-d)),neg(h))
                     for k in ks)
    rng=random.Random(code)
    seen=set()
    for trial in range(16):
        seven=tuple(sorted(R[:7] if not trial else rng.sample(R,7)))
        if seven in seen: continue
        seen.add(seven)
        states={(0,0)}
        for x in seven:
            states |= {(d+1,add(h,x)) for d,h in states}
        sure=[full^c for c in cover]
        for d,h in sorted(states,reverse=True):
            if d<=1: continue
            z=extra(d,h)
            for i in range(3): sure[i] &= z[i]
            if not any(sure): break
        for i in range(3): cover[i] |= sure[i]
        if hasK(cover[0]&cover[1]&cover[2]): return "seven"
    # Restrict to at most m-1 positions (complements are already used).
    # Largest test uses all m-1 when m<=13.
    for s,trials in [(8,4),(9,3),(10,2),(min(12,len(R)-1),2)]:
        T=evaluations(s)
        for _ in range(trials):
            chosen=rng.sample(R,s)
            states=[(0,0)]
            for x in chosen:
                states += [(d+1,add(h,x)) for d,h in states]
            rows=[(T[v]|1,extra(d,h)) for v,(d,h) in enumerate(states)
                  if 1<d<len(R)-1]
            failed=0
            while True:
                av=[g for g in kernels if not g&failed]
                if not av: break
                g=min(av,key=lambda g:sum((g&~c).bit_count() for c in cover))
                unresolved=[(i,h) for i in range(3) for h in bits(g&~cover[i])]
                if not unresolved: return "polynomial"
                for i,h in unresolved:
                    basis={}
                    for row,z in rows:
                        if z[i]>>h&1: continue
                        q=row
                        while q>1:
                            p=q.bit_length()
                            if p not in basis:
                                basis[p]=q; break
                            q ^= basis[p]
                        if q==1: break
                    else:
                        cover[i] |= 1<<h
                        continue
                    failed |= 1<<h
                    break
    return "open"

counts=[1]
for _ in range(16):
    counts=[sum(counts[max(0,k-2):k+1]) for k in range(len(counts)+2)]
reps={3**16-1}
for n in range(32,16,-1):
    stats=Counter(); shapes=Counter(); first=None; children=set()
    for c in sorted(reps):
        b,a=divmod(c,6561)
        if n<=20:
            kind=test(c,n)
            stats[kind]+=len(np.unique(orbit(c)))
            shapes[kind]+=1
            if kind=="open" and first is None: first=prof[a]+prof[b]
        if n>17:
            for j,m in enumerate(prof[a]+prof[b]):
                if m: children.add(int(orbit(c-P[j]).min()))
        if n<=20 and time.monotonic()-start>210: break
    if n<=20:
        print(n,"complete",sum(stats.values())==counts[n],"labelled",dict(stats),
              "orbits",dict(shapes),"first open",first,"sec",round(time.monotonic()-start,1),flush=True)
        if first is not None or time.monotonic()-start>210: break
    reps=children
```
