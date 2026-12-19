```python
from itertools import combinations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic

# Exact branch of the search: all nine-terminal stacked triangulations.
# A message is the set of boundary (7:3)-coloring orbits that extend.
# Keep the inclusion-minimal messages, separately for each boundary labeling.
start = monotonic()
triples = [x for x in range(128) if x.bit_count() == 3]
def face(a,b,c):
    return (3-(a&b).bit_count(), 3-(a&c).bit_count(),
            3-(b&c).bit_count(), (a&b&c).bit_count())
def eligible(p):
    return 2*max(p) <= sum(p) <= 9
def compatible(q,p):
    return all(v-1 <= d <= v for d,v in zip(q[:3],p))
def fs(t):
    a,b,c,d,e,f = t
    return ((a,b,c),(a,d,e),(b,d,f),(c,e,f))

# Three pair intersections and the triple intersection determine all eight
# color-class multiplicities, hence the orbit under the seven color names.
a = 7
bs = {}
for b in triples:
    bs[(a&b).bit_count()] = b
types = sorted({face(a,b,c) for b in bs.values() for c in triples})
ix = {q:i for i,q in enumerate(types)}
patterns = set()
for b,c,d in product(bs.values(),triples,triples):
    patterns.add(tuple(ix[face(*s)] for s in
                       ((a,b,c),(a,b,d),(a,c,d),(b,c,d))))

labels3 = [p for p in product(range(1,5),repeat=3) if eligible(p)]
allowed = {p:sum(1<<i for i,q in enumerate(types) if compatible(q,p))
           for p in labels3}
labels4 = {p:[] for p in product(range(1,5),repeat=6)
           if all(eligible(q) for q in fs(p))}
for pat in patterns:
    q,r,s,t = map(types.__getitem__,pat)
    dist = (*q[:3],r[1],r[2],s[2])
    opts = [tuple(p for p in (v,v+1) if 1<=p<=4) for v in dist]
    for P in product(*opts):
        if P in labels4:
            labels4[P].append(pat)

class Join:
    def __init__(self,P,rows):
        self.labels = fs(P)
        self.cols = [defaultdict(int) for _ in range(4)]
        self.all = (1<<len(rows))-1
        for k,r in enumerate(rows):
            for j,i in enumerate(r):
                self.cols[j][1<<i] |= 1<<k
        self.memo = [{0:0} for _ in range(4)]
        self.proj = {0:0}
    def filter(self,j,msg):
        m = self.memo[j]
        if msg not in m:
            if msg == allowed[self.labels[j]]:
                m[msg] = self.all
            else:
                x = msg & -msg
                m[msg] = self.cols[j].get(x,0) | self.filter(j,msg^x)
        return m[msg]
    def project(self,rows):
        if rows not in self.proj:
            self.proj[rows] = sum(i for i,v in self.cols[0].items() if v&rows)
        return self.proj[rows]

joins = [Join(P,rows) for P,rows in labels4.items()]
def insert(antichain,v):
    if any((w&v)==w for w in antichain):
        return
    antichain.difference_update([w for w in antichain if (w&v)==v])
    antichain.add(v)

print("boundary orbits, tetrahedron face-orbit tuples, eligible triangle and "
      "tetrahedron labelings:",len(types),len(patterns),len(labels3),len(joins),
      flush=True)
dp = [{p:{m} for p,m in allowed.items()}]
for n in range(1,7):
    cur = {p:set() for p in labels3}
    splits = [(i,j,n-1-i-j) for i in range(n) for j in range(n-i)]
    for J in joins:
        p,a,b,c = J.labels
        D = cur[p]
        if 0 in D:
            continue
        for i,j,k in splits:
            for x in dp[i][a]:
                u = J.filter(1,x)
                for y in dp[j][b]:
                    v = u & J.filter(2,y)
                    for z in dp[k][c]:
                        insert(D,J.project(v & J.filter(3,z)))
    assert all(cur.values())
    dp.append(cur)
    bad = [p for p,S in cur.items() if 0 in S]
    print("terminals",n+3,"minimal messages",sum(map(len,cur.values())),
          "minimum surviving boundary orbits",min(x.bit_count() for S in cur.values() for x in S),
          "boundary labelings admitting an empty message",bad,
          "seconds",round(monotonic()-start,2),flush=True)
    if bad:
        break
```
