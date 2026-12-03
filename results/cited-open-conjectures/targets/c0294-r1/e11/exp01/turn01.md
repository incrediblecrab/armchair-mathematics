```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb

w = (0, 1, 4, 11, 17, 35, 34)
old = (0, 1, 4, 11, 22, 35, 34)

def conv(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out

def root_rows(r):
    d = comb(r, 3)**4
    p = [[comb(a, j)*comb(r-a, 3-j) for j in range(4)] for a in range(r+1)]
    pairs = {(a,b):conv(p[a],p[b]) for a in range(r+1) for b in range(a,r+1)}
    for a in range(r//2+1):
        for b in range(a, r+1):
            for c in range(max(b, r-a-b), (2*r-a-b)//2+1):
                e = 2*r-a-b-c
                q = conv(pairs[a,b], pairs[c,e])
                h = (q[6],) + tuple(q[6-i]+q[6+i] for i in range(1,7))
                assert sum(h) == d
                yield (a,b,c,e),h

for r in range(12,53):
    best, winners, count = -1, [], 0
    for a,h in root_rows(r):
        count += 1
        val = 15*sum(x*y for x,y in zip(w,h))
        if val > best:
            best, winners = val, [a]
        elif val == best:
            winners.append(a)
    mean = Fraction(best,comb(r,3)**4)
    if r in (12,13,14,16,24,36,52) or mean < 40:
        print("root",r,count,winners,"max total mean",mean,"margin",40-mean)
    if r == 12 and mean < 40:
        print("seed implied minimum good selections, if local bound holds:",
              -(-((40-mean)*comb(r,3)**5/40).numerator //
                ((40-mean)*comb(r,3)**5/40).denominator))

def signed_profiles(pos=6, slots=15, budget=39, imbalance=0, scores=()):
    if pos == 0:
        if imbalance == 0:
            s = tuple(sorted(scores+(0,)*slots))
            if s >= tuple(-v for v in reversed(s)):
                yield s
        return
    for n in range(min(slots, budget//w[pos])+1):
        rem = slots-n
        for plus in range(n+1):
            bal = imbalance + pos*(2*plus-n)
            if abs(bal) <= (pos-1)*rem:
                yield from signed_profiles(pos-1, rem, budget-w[pos]*n, bal,
                                           scores+(pos,)*plus+(-pos,)*(n-plus))

def end_min(t):
    m = 2*min(t,15-t,5)
    return (t*(15-t)-3*m+1)//2

splits = [(t,u) for t in range(3,13) for u in range(3,16-t)
          if 15-t-u == 0 or 15-t-u >= 3]
stats, ends, examples = Counter(), Counter(), defaultdict(list)
all_s = list(signed_profiles())
for s in all_s:
    oc = sum(old[abs(v)] for v in s)
    if oc < 40:
        continue
    n4 = sum(abs(v)==4 for v in s)
    residual = sum(w[abs(v)] for v in s if abs(v)!=4)
    stats[n4,residual] += 1
    for t,u in splits:
        if -sum(s[:t]) >= end_min(t) and sum(s[-u:]) >= end_min(u):
            key = (n4,residual,t,u)
            ends[key] += 1
            if len(examples[key]) < 2:
                examples[key].append(dict(sorted(Counter(s).items())))
print("signed profiles modulo global reversal: all", len(all_s),
      "old",len(all_s)-sum(stats.values()),"new by (#4,residual)",sorted(stats.items()))
print("new profiles surviving disjoint opposite end inequalities (smallest scores first):")
for key,n in sorted(ends.items()):
    print(key,n,examples[key])
```

