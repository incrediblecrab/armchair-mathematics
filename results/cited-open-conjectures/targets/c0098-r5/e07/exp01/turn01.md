```python
from collections import Counter
from functools import cache
from itertools import groupby
from math import comb, prod

@cache
def parts(n, maximum):
    if n == 0:
        return ((),)
    return tuple((v,) + tail for v in range(min(n, maximum), 0, -1)
                 for tail in parts(n-v, v))

def populations(n, q, lo=1):
    if q == 1:
        if n >= lo:
            yield (n,)
        return
    for a in range(lo, n//q+1):
        for rest in populations(n-a, q-1, a):
            yield (a,) + rest

def search(p):
    stats = Counter()
    control = []
    survivors = []
    for m in range(3, (p-1)//3+1):
        for q in range(3, (p-1)//m+1):
            for pop in populations(p-m, q):
                raw = prod(comb(len(parts(a,m))+r-1,r)
                           for a,g in groupby(pop) for r in [sum(1 for _ in g)])
                stats['raw'] += raw
                options = []
                for a in pop:
                    opts = []
                    for ray in parts(a,m):
                        base = max(m+ray[0]-1, (m+a+2)//2)
                        if m+a+1+base <= p:
                            opts.append((ray,base))
                    options.append(opts)
                if not all(options):
                    continue
                cheap = [0]*(q+1)
                for i in reversed(range(q)):
                    cheap[i] = cheap[i+1]+min(b for _,b in options[i])

                def profiles(i, start, rem, rays, base):
                    if rem < cheap[i]:
                        return
                    if i < q:
                        for j in range(start,len(options[i])):
                            ray,b = options[i][j]
                            if b+cheap[i+1] <= rem:
                                same = i+1<q and pop[i+1]==pop[i]
                                yield from profiles(i+1,j if same else 0,rem-b,
                                                    rays+(ray,),base+(b,))
                    else:
                        yield rays,base,rem

                for rays,base,slack in profiles(0,0,p-1,(),()):
                    stats['baseline'] += 1
                    # need[h] = minimum number of OUTSIDE slopes of cost >= h.
                    # Summing these nested threshold counts is rankwise merging.
                    H = 2*m-1
                    need = [0]*(H+1)
                    levels = []
                    for t in range(1,m+1):
                        if sum(r[0]>=t for r in rays) < 2:
                            continue
                        n = 1+sum(sum(w>=t for w in r) for r in rays)
                        levels.append((2*t-1,(n+4)//2))
                    for h,nslopes in levels:
                        for d in range(1,h+1):
                            need[d] = max(need[d],nslopes-q)
                    for i,r in enumerate(rays):
                        b = max(s[0] for j,s in enumerate(rays) if i!=j)
                        for rank,w in enumerate(r[q-2:],1):
                            for d in range(1,b+w):
                                need[d] = max(need[d],rank)
                    reserved = sum(need)
                    if reserved > slack:
                        continue
                    stats['rank profiles'] += 1
                    if p==23:
                        control.append((m,rays,base,reserved))
                    def budgets(i,left,k):
                        if i==q:
                            yield k
                            return
                        lo = k[-1] if i and rays[i]==rays[i-1] else base[i]
                        for x in range(lo,base[i]+left+1):
                            yield from budgets(i+1,left-(x-base[i]),k+(x,))
                    profile_stages = set()
                    for k in budgets(0,slack-reserved,()):
                        stats['budgets'] += 1
                        tight = [i for i in range(q) if k[i]==m+rays[i][0]-1
                                 and k[i]<=p-2]
                        ap = any(rays[i][0]>=2 for i in tight)
                        if ap and any(rays[i].count(rays[i][0])>2 for i in tight):
                            continue
                        stats['after antipodality budgets'] += 1
                        profile_stages.add('after antipodality profiles')
                        req = need.copy()
                        for h,nslopes in levels:
                            for d in range(1,h+1):
                                req[d] = max(req[d],nslopes-sum(x>=d for x in k))
                        # Chords from a fixed exterior fiber to distinct target
                        # fibers cannot use either source or target quotient ray.
                        for j,s in enumerate(rays):
                            for i,r in enumerate(rays):
                                if i==j:
                                    continue
                                for rank,w in enumerate(r,1):
                                    h = s[0]+w-1
                                    for d in range(1,h+1):
                                        available = sum(x>=d for x in k)-(k[i]>=d)-(k[j]>=d)
                                        req[d] = max(req[d],rank-available)
                        if sum(req)+sum(k)>p-1:
                            continue
                        stats['after chord capacities budgets'] += 1
                        profile_stages.add('after chord capacities profiles')
                        survivors.append((m,rays,k,tuple(req[1:]),ap))
                    stats.update(profile_stages)
    print('p',p,'counts',dict(sorted(stats.items())),flush=True)
    if p==23:
        print('control before budget assignments:',control,flush=True)
    print('final budgets by m, q, AP forced:',
          sorted(Counter((m,len(r),ap) for m,r,k,req,ap in survivors).items()),flush=True)
    for row in survivors[:60]:
        print(row)
    if len(survivors)>60:
        print('additional budget rows:',len(survivors)-60)

for p in (23,29):
    search(p)
```
