```python
from collections import Counter
from itertools import combinations, permutations
import numpy as np

L = [(a,b) for a in range(3) for b in range(3,6) if (a,b)!=(0,3)] + [(0,6),(3,6)]
Rcap = L + [(a+7,b+7) for a,b in L] + [(6,14),(13,14)]

def profile(n, edges, port):
    adj = [0]*n
    for a,b in edges:
        adj[a] |= 1<<b
        adj[b] |= 1<<a
    ans = Counter()
    for c in range(1<<n):
        if all((adj[v] & (c if c>>v&1 else ~c)).bit_count()
               + int(v==port and bool(c>>v&1)) <= 1 for v in range(n)):
            ans[("S" if c>>port&1 else "O", 2*c.bit_count()-n)] += 1
    return dict(sorted(ans.items()))

lp, rp = profile(7,L,6), profile(15,Rcap,14)
print("Black-parent cap profiles (counts):", lp, rp, flush=True)
assert set(lp)=={("O",-1)} and set(rp)=={("O",1),("S",-1)}

V = list(combinations(range(5),2))
E = [(i,j) for i,j in combinations(range(10),2) if set(V[i]).isdisjoint(V[j])]
print("Petersen vertex and edge orders:", V, E, flush=True)
ends = [(1<<i)|(1<<j) for i,j in E]
N = 1<<15
full = N-1
pc = np.array([i.bit_count() for i in range(N)], dtype=np.int16)
incident = [0]*N
for m in range(1,N):
    b = m & -m
    incident[m] = incident[m^b] | ends[b.bit_length()-1]

actions = []
for p in permutations(range(5)):
    q = [V.index(tuple(sorted((p[i],p[j])))) for i,j in V]
    actions.append([1<<E.index(tuple(sorted((q[i],q[j])))) for i,j in E])

colors = []
for c in range(1,1<<10,2):
    bb = sum(1<<e for e,z in enumerate(ends) if z&c==z)
    ww = sum(1<<e for e,z in enumerate(ends) if not z&c)
    colors.append((c.bit_count()-5,c,bb,ww,full^(bb|ww)))
colors.sort(key=lambda t: abs(t[0]))

def solve(T):
    sub = [0]
    while sub[-1]!=T:
        sub.append((sub[-1]-T)&T)
    rs = np.array(sub,dtype=np.int32)
    flags = np.zeros(len(rs),dtype=np.uint8)
    left = np.arange(len(rs))
    for h,c,bb,ww,cross in colors:
        rawmono = (bb|ww)&~T
        used = incident[rawmono]
        if used.bit_count()!=2*rawmono.bit_count():
            continue
        x = T&cross
        if x.bit_count()>10-used.bit_count():
            continue
        jobs = []
        w = x
        while w:
            b = w & -w
            w ^= b
            v = ends[b.bit_length()-1]
            jobs.append((b,v&c,v&~c))
        jobs.sort(key=lambda j: not bool((j[1]|j[2])&used))
        def choices(i,u,pos):
            if i==len(jobs):
                yield pos
                return
            b,a,d = jobs[i]
            if not u&a:
                yield from choices(i+1,u|a,pos|b)
            if not u&d:
                yield from choices(i+1,u|d,pos)
        for pos in choices(0,used,0):
            r = rs[left]
            base = h + pc[r&pos] - pc[r&(x^pos)]
            lo,hi = base-pc[r&bb], base+pc[r&ww]
            zero = (lo<=0)&(hi>=0)
            two = ((lo<=-1)&(hi>=-1)) | ((lo<=1)&(hi>=1))
            f = flags[left] | zero.astype(np.uint8) | (two.astype(np.uint8)<<1)
            flags[left] = f
            left = left[f!=3]
            if not len(left):
                return rs,flags
    return rs,flags

seen = set()
total = [0]*4
samples = {i:[] for i in range(3)}
reps = 0
for T in range(N):
    if T in seen:
        continue
    idx = [j for j in range(15) if T>>j&1]
    orb = {sum(a[j] for j in idx) for a in actions}
    assert not (orb & seen)
    seen.update(orb)
    rs,f = solve(T)
    reps += 1
    for i,n in enumerate(np.bincount(f,minlength=4)):
        total[i] += len(orb)*int(n)
        if i<3 and n and len(samples[i])<10:
            samples[i].extend((T,int(r),len(orb)) for r in rs[f==i][:10-len(samples[i])])
assert len(seen)==N and sum(total)==3**15
print("Subdivision-mask orbits:",reps)
print("Labeled counts [neither, zero only, magnitude two only, both]:",total)
print("Exceptional samples (subdivision mask, R submask, subdivision orbit size):",samples)
```
