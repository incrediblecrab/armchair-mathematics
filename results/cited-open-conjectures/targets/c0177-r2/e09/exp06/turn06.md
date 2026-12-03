```python
from itertools import product, combinations
from collections import Counter
from functools import lru_cache

R = (1,1,2,3)
P = [p for p in product(*(range(r+1) for r in R)) if p.count(0)==1]
def enc(row):
    return sum(1<<P.index(tuple(map(int,s))) for s in row.split())

tri = {0x1738e,0x1f3cf,0x1b3cf,0x1e38e,0x1638e,0x1e186,0x1d34d,
       0x18104,0x730c,0x1530c,0x1728a,0x1c30c,0x1f38e}
pent = {enc(row) for row in [
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1101 1102 1103 1110 1120',
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1101 1102 1103 1120',
    '0111 0113 0121 0122 0123 1011 1013 1021 1022 1023 1101 1102 1103 1110 1120',
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1102 1103 1110 1120',
    '0111 0112 0113 0123 1011 1012 1013 1023 1102 1103 1120',
    '0112 0113 0121 0122 1012 1013 1021 1022 1101 1102 1103 1110 1120',
    '0111 0112 0113 0121 0122 0123 1011 1012 1013 1021 1022 1023 1101 1102 1110 1120',
    '0112 0113 0121 0122 0123 1012 1013 1021 1022 1023 1101 1102 1103 1110 1120']}
seed = tri|pent

class Join:
    def __init__(self,n,free):
        self.pos = list(range(int(free),n))
        D = [[min(abs(i-j),n-abs(i-j)) for j in range(n)] for i in range(n)]
        self.hubs = [h for h in product(range(4),repeat=n)
                     if all(h[i]!=h[j] or D[i][j]>R[h[i]] for i,j in combinations(range(n),2))]
        # Each bit denotes one hub colouring and an independent subset of
        # occupied positions where the attached root receives B.
        self.accept = {i:[] for i in self.pos}
        self.group = [0]*(len(P) if free else len(self.hubs))
        k = 0
        for z,h in enumerate(self.hubs):
            allowed = {}
            for i in self.pos:
                for b in (0,1):
                    allowed[i,b] = sum(1<<a for a,p in enumerate(P)
                        if (p[3]==0)==b and all(p[c]+1+D[i][j]>R[c] for j,c in enumerate(h)))
            base = [min([r]+[D[0][j] for j in range(n) if h[j]==c]) for c,r in enumerate(R)]
            for bs in product(range(2),repeat=len(self.pos)):
                marked = [i for i,b in zip(self.pos,bs) if b]
                if any(D[i][j]==1 for i,j in combinations(marked,2)):
                    continue
                for i,b in zip(self.pos,bs):
                    self.accept[i].append(allowed[i,b])
                out = z
                if free:
                    # An arm starts at least two edges from vertex 0. Only
                    # colour B on an attached root can lower its capped profile.
                    p = base[:]
                    p[3] = min([p[3]]+[D[0][i]+1 for i in marked])
                    out = P.index(tuple(p))
                self.group[out] |= 1<<k
                k += 1
        self.all = (1<<k)-1

    @lru_cache(None)
    def mask(self,t,i):
        return sum(1<<j for j,a in enumerate(self.accept[i]) if a&t)

    @lru_cache(None)
    def project(self,m):
        return sum(1<<j for j,g in enumerate(self.group) if g&m)

    def mix(self,pool):
        counts,ex = {self.all:1},{self.all:()}
        for i in self.pos:
            sig = {}
            for t in sorted(pool):
                s = self.mask(t,i)
                num,rep = sig.get(s,(0,t))
                sig[s] = num+1,rep
            nxt,example = Counter(),{}
            for m,count in counts.items():
                for s,(num,t) in sig.items():
                    key = s&m
                    nxt[key] += count*num
                    example.setdefault(key,ex[m]+(t,))
            counts,ex = nxt,example
        ans,example = Counter(),{}
        for m,num in counts.items():
            key = self.project(m)
            ans[key] += num
            example.setdefault(key,ex[m])
        assert sum(ans.values())==len(pool)**len(self.pos)
        return ans,example

rooted = {n:Join(n,True) for n in (3,5)}
closed = {n:Join(n,False) for n in (3,5)}
pool = set(seed)
print('starting tables triangle/pentagon/union',len(tri),len(pent),len(seed))
generation = 0
while True:
    generation += 1
    new = set()
    for n,j in rooted.items():
        counts,rep = j.mix(pool)
        new |= set(counts)-pool
        print('rooted generation',generation,'cycle',n,'input tables',len(pool),
              'tuples',sum(counts.values()),'output tables',len(counts),
              'novel',[hex(t) for t in sorted(set(counts)-pool)])
        assert 0 not in counts
    if not new:
        break
    pool |= new

for name,ts,n in [('triangle/triangle',tri,3),('pentagon/pentagon',pent,5),
                  ('seed mix/triangle',seed,3),('seed mix/pentagon',seed,5),
                  ('closure/triangle',pool,3),('closure/pentagon',pool,5)]:
    j = closed[n]
    counts,ex = j.mix(ts)
    hist = Counter()
    common = (1<<len(j.hubs))-1
    for m,f in counts.items():
        hist[m.bit_count()] += f
        common &= m
    worst = min(counts,key=int.bit_count)
    print(name,'histogram',sorted(hist.items()),'common labels',common.bit_count(),
          'minimum example',tuple(map(hex,ex[worst])),
          'common by (#A,#B)',dict(Counter((h.count(2),h.count(3)) for z,h in enumerate(j.hubs)
                                           if common>>z&1)))

# Sufficient local supports for extending a cycle with a single A or a
# single B (and no other high colour). Supports need not coexist in one model.
def supports(t):
    ps = [p for i,p in enumerate(P) if t>>i&1]
    return (any(p[2]==2 for p in ps),any(p[3]==3 for p in ps),
            *(any(p[c]==0 and p[3]>=2 for p in ps) for c in (0,1)))

print('four support tests, seed',dict(Counter(supports(t) for t in seed)),
      'closure',dict(Counter(supports(t) for t in pool)))
```
