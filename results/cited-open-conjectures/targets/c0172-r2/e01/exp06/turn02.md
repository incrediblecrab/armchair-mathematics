```python
from itertools import product
from collections import Counter

# Work backwards. Seek a common invariant for *every length* of proper-core
# suffix, not merely a nonempty frontier for each of several short words.
# Requiring the suffix to work before adding any guards is sufficient, not
# necessary: a guard in a rainbow face can take its missing fourth color.
rings = [x for x in product(range(4), repeat=5)
         if all(x[i] != x[i-1] for i in range(5))]
def rename(x):
    order = list(dict.fromkeys(x))
    order += sorted(set(range(4)) - set(order))
    return tuple(order.index(c) for c in range(4))
def canon(x):
    p = rename(x)
    return tuple(p[c] for c in x)
T = sorted(set(map(canon, rings)))
idx = {t:i for i,t in enumerate(T)}
def bit(i,c):
    return 1 << (4*i+c)
def query(t, cross, perm=(0,1,2,3)):
    m = 0
    for i in range(5):
        seen = {t[i-1], t[(i+1)%5], *cross[i]}
        # A proper suffix side always supplies at least two non-own colors.
        if t[i] not in seen:
            for c in set(range(4)) - seen - {t[i]}:
                m |= bit(i,perm[c])
    return m

# Include even the possible two-color deficits of an improper incoming side.
Q = []
for t in T:
    choices = []
    for i in range(5):
        cc = sorted(set(range(4)) - {t[i-1], t[i], t[(i+1)%5]})
        choices.append([sum(bit(i,c) for j,c in enumerate(cc) if s>>j&1)
                        for s in range(1<<len(cc))])
    Q.append(sorted(sum(x) for x in product(*choices)))
base = []
for t,qs in zip(T,Q):
    if len(set(t)) != 3:
        base.append(0)
        continue
    c, = set(range(4))-set(t)
    demand = query(t, [(c,)]*5)
    base.append(sum(1<<j for j,q in enumerate(qs) if not q & demand))
ids = [{q:j for j,q in enumerate(qs)} for qs in Q]
covers = [{q:sum(1<<j for j,v in enumerate(qs) if not v&q) for q in qs}
          for qs in Q]

K = [k for k in product(range(5), repeat=5) if sum(k)==5]
def edges(k):
    j=0
    e=set()
    for i,d in enumerate(k):
        for h in range(d+1):
            e.add((i,(j+h)%5))
        j+=d
    return e
meta = [(r,idx[canon(r)],rename(r)) for r in rings]
trans = {}
outer_good = {}
for k in K:
    e = edges(k)
    a = [tuple(j for ii,j in e if ii==i) for i in range(5)]
    b = [tuple(i for i,jj in e if jj==j) for j in range(5)]
    rows = {}
    starts = set()
    for it,t in enumerate(T):
        for r,ir,p in meta:
            if any(t[i]==r[j] for i,j in e):
                continue
            left = query(t, [tuple(r[j] for j in z) for z in a])
            right = query(r, [tuple(t[i] for i in z) for z in b],p)
            key = (it,left,ir)
            test = 1 << ids[ir][right]
            rows[key] = rows.get(key,0) | test
            if left==0:
                starts.add((ir,test))
    trans[k] = [(it,covers[it][left],ir,test)
                for (it,left,ir),test in rows.items()]
    outer_good[k] = starts

def pred(k,S):
    out=[0]*len(T)
    for it,cover,ir,test in trans[k]:
        if S[ir]&test:
            out[it] |= cover
    return out
S=base[:]
print('indexed fans',len(K),'proper rim types',len(T),
      'incoming queries',sum(map(len,Q)))
for n in range(1000):
    print('depth',n,'common queries',sum(x.bit_count() for x in S),
          'by rim',[x.bit_count() for x in S],
          'strong proper starts',sum(any(S[i]&v for i,v in z)
                                     for z in outer_good.values()))
    nxt=S[:]
    for k in K:
        out=pred(k,S)
        for i,v in enumerate(out):
            nxt[i] &= v
    if nxt==S:
        break
    S=nxt
# The intersection is rotation-invariant: rotating an outer rim permutes K
# and merely rotates its inner rim. Thus independent sleeve offsets are covered.
print('fixed point by canonical rim',[(t,hex(s)) for t,s in zip(T,S) if s])
print('single-sleeve output sizes from cap',sorted(Counter(
    sum(x.bit_count() for x in pred(k,base)) for k in K).items()))
```
