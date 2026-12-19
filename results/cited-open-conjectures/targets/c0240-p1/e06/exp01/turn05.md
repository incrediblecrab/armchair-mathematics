```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import chain
from operator import xor
from random import Random
import base64, json, zlib

packed = 'c-nPUTaLsa47*T1N*=(RrRx2!v9L_HH1>|f2bSYFW}xT!k@JuuDkd%=RoW%zd1IGYt8-0oVNS3hSS46P>=IX>>qd-pFw((D2O}K}Iyg~tqUJ=+K`lsSkjj9{N>~+GEhD3*>s)KEBrzq4DM?I8VhV{VNlZy%N)l5@Oi5x&5>rS_Nn#3#DI}&TF(dOBna9XH2J;x1$H+Ve^B9@OU><{cEY0J@ffEM~4xBh}aNyv;lY<~S0XhLXk#s6BYGSl!e+{G@|36<tp?pSK)wj!4dK-vsmn(51aSU{Rk4TRYKb`|AeV9J#c4RL`K=0Y7wWp>fjSAkTLhBF1!K*`Ge`<JK{dw(YyFSjZY%k{<S?&JBzwvDhU15F1T(?`CI4yA^=~iT<PUSw9m#zUPUOM0J!>h`YzxB7--B{j(m-b?m+y7#W-w%)Gus;'
models = json.loads(zlib.decompress(base64.b85decode(packed)))
assert len(models) == 3 and sum(len(r) for _,_,r in models) == 99

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m-=u

def certificate(n,D,blocks):
    rng=Random(n+sum(1<<x for x in D))
    incident=[[i for i,b in enumerate(blocks) if x in b] for x in range(n)]
    for attempt in range(1,2001):
        col=[0]*n
        for i,x in enumerate(D): col[x]=1<<i
        spans=[]
        for b in blocks:
            span={0}
            for x in b:
                if col[x]: span |= {z^col[x] for z in span}
            spans.append(span)
        remaining=set(range(n))-set(D)
        while remaining:
            options=[]
            for x in sorted(remaining):
                bad=set(chain.from_iterable(spans[i] for i in incident[x]))
                options.append((256-len(bad),rng.random(),x,bad))
            size,_,x,bad=min(options)
            if not size: break
            c=rng.choice([z for z in range(1,256) if z not in bad])
            col[x]=c
            for i in incident[x]: spans[i] |= {z^c for z in spans[i]}
            remaining.remove(x)
        if not remaining: return col,attempt
    return None,2000

for n,D,pools in models:
    blocks=[tuple((x+t)%n for x in D) for t in range(n)]
    col,attempts=certificate(n,D,blocks)
    print("model",n,D,"anchor pools",len(pools),"columns",col,"attempts",attempts,flush=True)
    if col is None: continue

    # Independent verifier: enumerate all 256 actual holes of every translate.
    # A shared placement makes two distinct holes get different XOR colors.
    P=defaultdict(int)
    colors={}
    for t,b in enumerate(blocks):
        local=set()
        for m in range(256):
            h=sum(1<<b[i] for i in bits(m))
            c=reduce(xor,(col[x] for x in bits(h)),0)
            assert c not in local
            local.add(c)
            P[h]|=1<<t
            colors[h]=c
        assert local==set(range(256))
    groups=defaultdict(list)
    for h,p in P.items(): groups[p].append(h)
    used=Counter()
    for J,expected_masks,expected_weight in pools:
        M=sum(1<<((-D[j])%n) for j in J)
        W={p:len(hs) for p,hs in groups.items() if p&M and p.bit_count()>=len(J)}
        while True:
            new={p:v for p,v in W.items() if sum(z for q,z in W.items() if p&q)>=257}
            if len(new)==len(W): break
            W=new
        assert (len(W),sum(W.values()))==(expected_masks,expected_weight)
        palette={colors[h] for p in W for h in groups[p]}
        used[len(palette)]+=1
    print("distinct self-compatible holes",len(P),"exact optimum",256,
          "residual-pool color bounds and multiplicities",sorted(used.items()),flush=True)
```
