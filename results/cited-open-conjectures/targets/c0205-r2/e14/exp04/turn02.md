```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start_time = time.monotonic()
starts = (0,0,2,3,4,4,5,7,8,9,10,11,12,13)
lengths = (4,5,4,4,4,5,5,5,5,5,4,4,4,5)
A = [{(s+t)%14 for t in range(d)} for s,d in zip(starts,lengths)]
cs = [sum(j in a for a in A) for j in range(14)]
hr,lr = ([i for i in range(14) if lengths[i]==d] for d in (5,4))
hc,lc = ([j for j in range(14) if cs[j]==d] for d in (5,4))
H0 = {(i,j) for i in range(7) for j in range(7) if hc[j] in A[hr[i]]}
F0 = {(i,j) for i in range(7) for j in range(7) if lc[j] in A[lr[i]]}
sq = [[(i,j) for i,j in sorted(H0) if starts[hr[i]] in rs and hc[j] in js]
      for rs,js in [((0,13),(0,3)),((8,9),(11,12))]]
assert list(map(len,sq)) == [4,4] and len(F0)==8
pop = int.bit_count
bits = [tuple(i for i in range(7) if m>>i&1) for m in range(128)]
def tr(rows):
    return tuple(sum((r>>j&1)<<i for i,r in enumerate(rows)) for j in range(7))
def canon(E):
    rows = tuple(sum(1<<j for a,j in E if a==i) for i in range(7))
    groups = [tuple(i for i,r in enumerate(rows) if pop(r)==d)
              for d in sorted({pop(r) for r in rows})]
    cols = min(tuple(sorted(tr([rows[i] for p in ps for i in p])))
               for ps in product(*(permutations(g) for g in groups)))
    return tr(cols)
Hs = Counter(canon(H0-{x,y}) for x,y in product(*sq))
Fs = Counter(canon(F0-set(x)) for x in combinations(sorted(F0),2))
print("canonical H and F counts / multiplicities:",len(Hs),sorted(Hs.values()),
      len(Fs),sorted(Fs.values()),flush=True)
def unions(rows):
    u=[0]*128
    for m in range(1,128):
        b=m&-m
        u[m]=u[m^b]|rows[b.bit_length()-1]
    return u

# Exact b-matching feasibility for a single forbidden rectangle.
# For p selected rows inside U and q outside, the p+q largest possible
# demand is attained by taking the highest degrees in each class.
@lru_cache(None)
def feas(inside,outside,inj,outj):
    for p in range(len(inside)+1):
        for q in range(len(outside)+1):
            if sum(inside[:p])+sum(outside[:q]) > (
                    sum(min(q,d) for d in inj)+sum(min(p+q,d) for d in outj)):
                return False
    return True
@lru_cache(None)
def margins(rd,cd):
    assert sum(rd)==sum(cd)
    def splits(degs):
        return [(tuple(sorted((degs[i] for i in bits[m]),reverse=True)),
                 tuple(sorted((degs[i] for i in bits[127^m]),reverse=True)))
                for m in range(128)]
    sr,sc=splits(rd),splits(cd)
    # A perfect diagonal demands |U|+|J|<=7. On the other mixed block
    # the same is true, so a witness of total size 12 has deficit 0,1,2.
    byj=[[[] for j in range(128)] for a in range(3)]
    for j in range(128):
        for u in range(128):
            a=7-pop(u)-pop(j)
            if 0<=a<=2 and feas(*sr[u],*sc[j]):
                byj[a][j].append(u)
    return byj
def witness_options(H,F):
    # P = low rows to high columns; transpose(Q) = low columns to high rows.
    P=margins(tuple(4-pop(r) for r in F),tuple(5-pop(c) for c in tr(H)))
    T=margins(tuple(4-pop(c) for c in tr(F)),tuple(5-pop(r) for r in H))
    fu=unions(F)
    es=[(i,j) for i,r in enumerate(H) for j in bits[r]]
    opts={e:[] for e in es}
    for I in range(1,128):
        single=multiple=0
        for i in bits[I]:
            multiple |= single&H[i]
            single |= H[i]
        for J in range(1,128):
            hits=single&J
            if pop(hits)!=1 or hits&multiple: continue
            j=hits.bit_length()-1
            i=next(i for i in bits[I] if H[i]&hits)
            dest=opts[i,j]
            for a in range(3):
                ws=T[2-a][I]
                if not ws: continue
                for U in P[a][J]:
                    L=(I<<7)|U
                    f=fu[U]
                    dest.extend((L,(J<<7)|w) for w in ws if not w&f)
    return opts

# For distinct critical arcs with the same head, the positive shores
# are disjoint; for a common tail the negative shores are disjoint.
# Under a mixed diagonal, positive shores are row sets, negative shores
# are column sets. No diagonal needs to be fixed to apply this test.
def star_filter(opts):
    while all(opts.values()):
        old=sum(map(len,opts.values()))
        for axis in (0,1):
            groups={}
            for e in opts:
                groups.setdefault(e[1-axis],[]).append(e)
            for group in groups.values():
                if len(group)<2: continue
                for e in group:
                    unions_={0}
                    for g in group:
                        if g!=e:
                            ms={x[axis] for x in opts[g]}
                            unions_={p|q for p in unions_ for q in ms if not p&q}
                    if not unions_:
                        opts[e]=[]
                        return False
                    ok=np.zeros(16384,dtype=bool)
                    ok[list(unions_)]=True
                    for b in range(14):
                        v=ok.reshape(-1,2,1<<b)
                        v[:,1,:] |= v[:,0,:]
                    opts[e]=[x for x in opts[e] if ok[16383^x[axis]]]
                    if not opts[e]: return False
        if sum(map(len,opts.values()))==old: return True
    return False

hist=Counter()
stages=Counter()
profile=[]
for hi,(H,mh) in enumerate(sorted(Hs.items())):
    sub=Counter()
    for fi,(F,mf) in enumerate(sorted(Fs.items())):
        m=mh*mf
        opts=witness_options(H,F)
        lens=list(map(len,opts.values()))
        assert len(lens)==13
        hist[sum(v>0 for v in lens)]+=m
        if all(lens):
            stages["individual"]+=m
            if star_filter(opts):
                stages["star-consistent"]+=m
                sizes=list(map(len,opts.values()))
                profile.append((hi,fi,m,min(sizes),sum(sizes),max(sizes)))
                sub["star-consistent"]+=m
            else:
                sub["failed star"]+=m
        else:
            sub["failed individual"]+=m
    print("H class",hi,H,"multiplicity",mh,dict(sub),flush=True)
print("individually witnessable heavy cells, weighted:",sorted(hist.items()))
print("screen stages, labeled:",dict(stages),"out of",sum(hist.values()))
print("remaining classes (H,F,multiplicity,min/sum/max rectangle counts):",profile)
print("elapsed",round(time.monotonic()-start_time,2))
```
