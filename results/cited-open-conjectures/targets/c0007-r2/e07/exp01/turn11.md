```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

# At 210 let D(v)=17-d_red(v). For every 12-set W,
# e(complement W) = 210-12*17+D(W)+e(W) = 6+D(W)+e(W).
# Every triangle-free W has e(W)<=29 by the exhaustive 301-side list.
# Thus EVERY triangle-free 12-set contains an irregular vertex.
# In particular, when r=1 two disjoint such sets are impossible,
# independently of the disjoint-12 SAT calculation in turn 9.

R=[0x55295ebbc1a0570,0x55295ebbc1e0570,0x55295ebbc1e0470,
   0x24c607cfae1c01f0,0x5aa8aaafc156780]
P=list(combinations(range(12),2))
signatures=set()
for j,m in enumerate(R):
    E=[q for t,q in enumerate(P) if m>>t&1]
    adj=[{b if a==v else a for a,b in E if v in (a,b)} for v in range(12)]
    loc=Counter()
    for total in range(6):
        if 6+total+len(E)<36: continue
        for q in combinations_with_replacement(range(12),total):
            D=tuple(q.count(v) for v in range(12))
            # W is the common red side of a regular red pair; every
            # w misses L[w] of its 13 outside vertices in blue.
            L=[len(adj[v])-4+D[v] for v in range(12)]
            if min(L)<0: continue
            # If an edge misses at most one column, its common red
            # neighbours include a disjoint triangle-free 12-set.
            if min(L[a]+L[b] for a,b in E)<2: continue
            loc[tuple(sorted((d for d in D if d),reverse=True))]+=1
            for a,b in E:
                if D[a] or D[b]: continue
                for x,y in ((a,b),(b,a)):
                    cells=[[] for _ in range(4)]
                    for v in range(12):
                        if v in (x,y): continue
                        cells[int(v not in adj[x])+2*int(v not in adj[y])].append(D[v])
                    assert not cells[0]
                    signatures.add(tuple(tuple(sorted(t,reverse=True)) for t in cells[1:]))
    print("12-side",j,"deficit partitions with no exposed disjoint 12-side",
          sorted(loc.items()),flush=True)
    assert all(len(part)>=2 for part in loc)
print("distinct rooted 12-side signatures, with deficits:",len(signatures),flush=True)

# Consequently at r=1 there is NO triangle-free 12-side of a regular
# red pair, so every regular red pair has at most two common blues.
# Recheck from the literal AP6 clauses that an all-regular 11-side
# under that cap is impossible. Its local degrees are 3..5, and a
# local red edge xy has at least 11-d(x)-d(y) common blues. Thus
# d(x)+d(y)>=9, every degree is >=4, and degree-4 vertices are independent.
V=range(11)
pool=IDPool()
edge={q:pool.id() for q in combinations(V,2)}
base=[[-edge[a,b],-edge[a,c],-edge[b,c]] for a,b,c in combinations(V,3)]
base.extend([edge[a,f],edge[b,f],edge[b,e],edge[c,e],edge[c,d]]
            for a,b,c,d,e,f in combinations(V,6))
heavy=[]
for a in V:
    row=[t for q,t in edge.items() if a in q]
    base+=CardEnc.atleast(row,bound=4,vpool=pool).clauses
    base+=CardEnc.atmost(row,bound=5,vpool=pool).clauses
    t=pool.id(); heavy.append(t)
    base.extend([-t,*c] for c in CardEnc.atleast(row,bound=5,vpool=pool).clauses)
for (a,b),t in edge.items(): base.append([-t,heavy[a],heavy[b]])
with Solver(name="g4",bootstrap_with=base,with_proof=True) as s:
    assert not s.solve()
    pf=s.get_proof()
with Solver(name="m22",bootstrap_with=base) as ck:
    nr=0
    for line in pf:
        if line.startswith("d"): continue
        c=list(map(int,line.split())); assert c.pop()==0
        assert not ck.propagate(assumptions=[-u for u in c])[0]
        ck.add_clause(c); nr+=1
    assert not ck.propagate()[0]
print("all-regular 11-side conditional exclusion, checked RUP additions:",nr,flush=True)

bits=(1,2,4,8)
maps=[tuple(sum(p[i] for i in range(4) if m>>i&1) for m in range(16))
      for p in permutations(bits)]
orbit=set()
for t in (5,6,7):
    for D in combinations_with_replacement([m for m in range(1,16) if m.bit_count()>1],t):
        if sum(m.bit_count()-1 for m in D)!=7: continue
        s=tuple(7-sum(bool(m&b) for m in D) for b in bits)
        if min(s)<0 or max(s)>4 or sum(s)+t!=21: continue
        seq=D+tuple(b for b,k in zip(bits,s) for _ in range(k))
        orbit.add((tuple(sorted(s,reverse=True)),min(tuple(sorted(p[m] for m in seq)) for p in maps)))
Ts=sorted(orbit,key=lambda a:(tuple(-k for k in a[0]),a[1]))
assert len(Ts)==18

# Stronger root selection for r=1 at 210 (not valid merely from the
# 212 argument): v has degree 12, so its 12 blue neighbours B are all
# regular. They contain a red triangle, since a triangle-free B would
# give e(complement B)<=35. The blue neighbourhoods of that triangle's
# three regular vertices have union of size <=3*7-2 (all contain v).
# At least three vertices outside the triangle see it entirely in red;
# none is v. Choose any to complete the regular K4.
assert 6+max(m.bit_count() for m in R)<36 and 25-3-(3*7-2)>=1
pairs=list(combinations(bits,2))
r1=Counter()
left=[]
for i,(_,seq) in enumerate(Ts):
    h={a|b:sum(m&(a|b)==(a|b) for m in seq) for a,b in pairs}
    for mark in set(seq):
        if mark.bit_count()<3: continue
        r1["root mark >=3"]+=1
        if max(h.values())>2: continue
        r1["after 12-side exclusion"]+=1
        # A regular-root pair with h=2 exposes an 11-side. It must
        # contain v, so neither of its two root bits may occur in mark.
        if any(mark&k for k,v in h.items() if v==2): continue
        left.append((i,mark))
print("210, r=1 independent branch cover:",dict(r1),"survivors",left,flush=True)
assert not left

# Audit ALL deficit placements for the h>=3 templates, counting by
# mask value, never by an assumed order. For r>1 the no-disjoint-12
# filter here uses the separate turn-9 exclusion. It is only a
# necessary-condition projection; its survivors are NOT SAT witnesses.
parts=((5,),(4,1),(3,2),(3,1,1),(2,2,1),(2,1,1,1),(1,1,1,1,1))
for i,(_,seq) in enumerate(Ts):
    cnt=Counter(seq); ms=sorted(cnt)
    hh={(a,b):sum(m&(a|b)==(a|b) for m in seq) for a,b in pairs}
    if max(hh.values())<3: continue
    if max(hh.values())>3:
        print("template",i,"impossible: common red side has >=13 vertices")
        continue
    big=[]
    for (a,b),h in hh.items():
        if h!=3: continue
        c,d=sorted(set(bits)-{a,b})
        big.append((c,d,c|d))
    before=Counter(); after=Counter()
    for part in parts:
        groups=sorted(Counter(part).items(),reverse=True)
        for loc in product(*(combinations_with_replacement(ms,k) for _,k in groups)):
            used=Counter(m for tup in loc for m in tup)
            if any(k>cnt[m] for m,k in used.items()): continue
            before[part]+=1
            D={m:[0]*(cnt[m]-used[m]) for m in ms}
            for (val,_),tup in zip(groups,loc):
                for m in tup:D[m].append(val)
            sig={m:tuple(sorted(ds,reverse=True)) for m,ds in D.items()}
            if all(tuple(sig.get(m,()) for m in triple) in signatures for triple in big):
                after[part]+=1
    print("210 template",i,"placements before/after simultaneous rooted 12-side tests:",
          [(part,before[part],after[part]) for part in parts],flush=True)
```
