```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random
from time import monotonic

# Enlarge the planted-split search from a single coordinate cut to EVERY
# partition of the coordinates, including interleaved spans. Assign unused
# coordinates to B canonically, so the exact split census has no duplicates.
rng = Random(170007)
start = monotonic()
R = 17
H = tuple((4+t) << (j-2) for j in range(2,R) for t in range(4)
          if (4+t) << (j-2) > 4)
ALL = (1 << R)-1
opts = {}
for j in range(R):
    bucket = tuple(v for v in H if v.bit_length()==j+1)
    for window in range(8):
        U = tuple(v for v in bucket if not (v & ~(window << max(0,j-2))))
        opts[j,window] = [
            (t,len(t),sum((v>>(j-1))&1 for v in t) if j>=1 else 0,
             sum((v>>(j-2))&1 for v in t) if j>=2 else 0)
            for n in range(len(U)+1) for t in combinations(U,n)]

def anchor_machine(color, low, need):
    inc = [sum((v>>j)&1 for v in low) for j in range(R)]
    buckets = [opts[j,(color >> max(0,j-2))&7] for j in range(R)]
    capacity = []
    s = 0
    for o in buckets:
        s += max(t[1] for t in o)
        capacity.append(s)
    def steps(j,k,c,d):
        for t,n,p,q in buckets[j]:
            if n>k or (n+c-inc[j])%4: continue
            if (color>>j)&1 and not (n or c or inc[j]): continue
            yield t,(j-1,k-n,d+p,q)
    @lru_cache(None)
    def count(j,k,c,d):
        if j<0: return int(k==c==d==0)
        if k<0 or k>capacity[j]: return 0
        return sum(count(*st) for _,st in steps(j,k,c,d))
    root = R-1,need,0,0
    def unrank(i):
        word=[]
        st=root
        while st[0]>=0:
            for t,nxt in steps(*st):
                z=count(*nxt)
                if i<z:
                    word.extend(t)
                    st=nxt
                    break
                i-=z
            else: raise AssertionError
        return tuple(sorted(word))
    return count(*root),unrank,count.cache_clear

families=[]
total=0
for color in range(1,ALL):
    if (color&3) not in (0,3): continue  # low mask 3 uses both coordinates
    alow = tuple(v for v in (1,2,3,4) if (v&color)==v)
    Bpool = tuple(v for v in H if not (v&color))
    acap = sum((v&color)==v for v in H)
    for zA in (False,True):
        low = ((0,) if zA else ())+alow
        if (64-len(low))%3: continue
        need=(64-len(low))//3
        bneed=38-need
        if acap<need or len(Bpool)<bneed: continue
        na,_,clear=anchor_machine(color,low,need)
        clear()
        if not na: continue
        nb=comb(len(Bpool),bneed)
        families.append((color,low,need,Bpool,bneed,na,nb))
        total+=na*nb
print("exact census: canonical coordinate/low allocations",len(families),
      "anchors",sum(f[-2] for f in families),"distinct splits",total,flush=True)
by_runs=Counter()
for color,low,need,bp,bn,na,nb in families:
    switches=((color^(color>>1)) & ((1<<16)-1)).bit_count()
    by_runs[switches]+=na*nb
print("exact split counts by number of color changes:",sorted(by_runs.items()),
      "max anchors/B choices per allocation",max(f[-2] for f in families),
      max(f[-1] for f in families),flush=True)

pred = [[sum(((((s>>(2*i))&3)-((t>>(2-i))&1))%4)<<(2*i)
             for i in range(3)) for s in range(64)] for t in range(8)]
def poly(high,low,exact=False):
    d=[1]+[0]*63
    buckets=[[] for _ in range(R)]
    for v in high*3+low:
        j=max(0,v.bit_length()-1)
        buckets[j].append((v<<2)>>j)
    for bucket in reversed(buckets):
        for t in bucket:
            if exact:
                d=[z+(d[p]<<120) for z,p in zip(d,pred[t])]
            else:
                d=[z|(d[p]<<1) for z,p in zip(d,pred[t])]
        d=d[::4]+[0]*48
    return d[0]

def get_b(pool,k,index):
    out=[]
    for i,v in enumerate(pool):
        if not k: break
        n=comb(len(pool)-i-1,k-1)
        if index<n:
            out.append(v);k-=1
        else: index-=n
    assert not k and not index
    return tuple(out)

# Traverse all coordinate allocations before taking more draws from one.
# For each extremal split (and each survivor of cutoff 5), independently
# count all 68-index choices, with no restriction on exchange or low terms.
rng.shuffle(families)
seen=Counter()
hist=Counter()
survivors=Counter()
worst=-1
least=None
checked=0
for epoch in range(30):
    for row,(color,la,an,bp,bn,na,nb) in enumerate(families):
        if monotonic()-start>242: break
        lb=tuple(v for v in range(5) if v not in la)
        if epoch>=na*nb: continue
        na2,get,clear=anchor_machine(color,la,an)
        assert na2==na
        if na*nb<=30:
            ai,bi=divmod(epoch,nb)
        else:
            ai,bi=(0,0) if epoch==0 else (rng.randrange(na),rng.randrange(nb))
        A=get(ai); B=get_b(bp,bn,bi)
        clear()
        assert len(A)==an and len(B)==bn
        assert all((sum((v>>j)&1 for v in la)+3*sum((v>>j)&1 for v in A))%4==0
                   for j in range(R))
        pa,pb=poly(A,la),poly(B,lb)
        assert pa>>64==1
        ex=pa & (pb>>4)
        x=(ex&-ex).bit_length()-1 if ex else 52
        hist[x]+=1; seen[row]+=1
        if x>worst or x>5:
            n=(poly(A+B,la+lb,True)>>(68*120))&((1<<120)-1)
            assert bool(n)==(x<52)
            checked+=1
            if x>5: survivors[x]+=1
            if least is None or n<least: least=n
            if x>worst:
                print("new maximum min x",x,"A coord mask",color,"tripled A",A,
                      "tripled B",B,"low A",la,"low B",lb,"indexed N68",n,
                      "all exchange layers",[j for j in range(52) if (ex>>j)&1],flush=True)
                worst=x
        if x==52: break
    if monotonic()-start>242 or worst==52: break
print("allocations sampled",len(seen),"of",len(families),"sample minimum-x histogram",
      sorted(hist.items()),"unrestricted indexed checks",checked,
      "cutoff-5 survivors by minimum x",sorted(survivors.items()),
      "least N68 in unrestricted checks",least,flush=True)
```
