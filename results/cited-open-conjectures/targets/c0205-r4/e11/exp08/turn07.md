```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd
from time import monotonic

# Exhaustive necessary-condition test, four-bag tier. Normalize a bag as a
# Q bag (reverse all arcs for a P bag). Its eight heavy arcs have arbitrary
# opposite endpoints: a column is a nonempty subset of its five rows.
start=monotonic()
B=range(5)
def bits(m):
    while m:
        z=m&-m; yield z.bit_length()-1; m-=z
def walk(a,r,A):
    R=1<<r; w=R
    while w:
        z=w&-w; w-=z; t=a[z.bit_length()-1]&A&~R
        R|=t; w|=t
    return R
def tr(a):
    return tuple(sum(1<<u for u in B if a[u]>>v&1) for v in B)
def perm(a,p):
    return tuple(sum(1<<j for j in B if a[p[i]]>>p[j]&1) for i in B)
S=[s for s in range(32) if s.bit_count()<=2]
syms=[u+v for u,v in product(permutations((0,1,2)),permutations((3,4)))]
seen=set(); bags=defaultdict(set); nc=0
for cs in product(*[list(combinations([v for v in B if u!=v],2+(u>=3))) for u in B]):
    a=tuple(sum(1<<v for v in c) for c in cs)
    if a in seen: continue
    orbit={perm(a,p) for p in syms}; seen.update(orbit)
    if not all((walk(a,r,31^s)&7).bit_count()>=3-s.bit_count()
               for s in S for r in bits(31^s)): continue
    nc+=len(orbit)
    q=tr(a); order=sorted(B,key=lambda i:4-q[i].bit_count())
    q=perm(q,order); h=tuple(4-row.bit_count() for row in q)
    out=[]
    for T in range(1,32):
        m=0
        for i in bits(T): m|=q[i]
        out.append((m&~T).bit_count())
    bags[h].add(tuple(out))
assert nc==2808

def patterns(h):
    Z={()}
    for i,k in enumerate(h):
        for _ in range(k):
            W=set()
            for a in Z:
                W.add(tuple(sorted(a+(1<<i,))))
                for j,c in enumerate(a):
                    if c>>i&1 or c.bit_count()>=4: continue
                    W.add(tuple(sorted(a[:j]+(c|1<<i,)+a[j+1:])))
            Z=W
    for a in sorted(Z):
        parent=list(B)
        def root(i):
            while parent[i]!=i: i=parent[i]
            return i
        good=True
        for c in a:
            rr=[root(i) for i in bits(c)]
            if len(set(rr))!=len(rr): good=False; break
            for r in rr: parent[r]=rr[0]
        if good: yield a

@lru_cache(None)
def rank2(U,A,C):
    a=U&A; c=U&C
    return int(bool(a or c))+int(bool(a and c and (a|c).bit_count()>=2))

# 'R'/'C': common local row/opposite column; 'B': both or empty;
# N_j: non-star with j arcs that can be isolated by one nonendpoint deletion.
def flip(t): return {'R':'C','C':'R'}.get(t,t)
def free(t): return not t.startswith('N')
data=defaultdict(set); counts=Counter(); purehist=Counter()
largest=(-1,None)
for h,interiors in sorted(bags.items()):
    for a in patterns(h):
        counts['forests']+=1
        edges=[(i,j) for j,c in enumerate(a) for i in bits(c)]
        assert len(edges)==8
        R=[sum(1<<k for k,(i,j) in enumerate(edges) if i==v) for v in B]
        C=[sum(1<<k for k,(i,j) in enumerate(edges) if j==v) for v in range(len(a))]
        boundary=[]; unique=[]
        for T in range(1,32):
            boundary.append(sum(bool(T&c) for c in a))
            m=0
            for j,c in enumerate(a):
                if (T&c).bit_count()==1: m|=C[j]&R[next(bits(T&c))]
            unique.append(m)
        poss=set()
        for out in interiors:
            m=0
            for i,(b,x) in enumerate(zip(boundary,out)):
                if x+b<3: break
                if x+b==3: m|=unique[i]
            else:
                # A pure witness has source contained in this bag. Distinct
                # pure witnesses cannot share tail (their Y shores intersect)
                # or head (both X shores have >=3 among five vertices).
                if any((z&m).bit_count()>1 for z in R+C): continue
                poss.add(m); purehist[m.bit_count()]+=1
                if m.bit_count()>largest[0]: largest=(m.bit_count(),(h,a,out,m))
        if not poss: continue
        members=[0]
        for c in C: members += [x|c for x in members]
        for D in members:
            # D = corresponding heavy block; K = cross heavy block.
            if sum(bool(c&D) for c in C)>5 or sum(not(c&D) for c in C)>5: continue
            K=255^D; d=D.bit_count(); k=8-d
            rr=[z for z in R if K&~z==0]; cc=[z for z in C if K&~z==0]
            # For a mixed witness with this cross block opposite the mixed
            # P/Q bags, all K edges other than the target must be covered by
            # at most one deleted vertex, neither endpoint of the target.
            localC=0
            for n,(i,j) in enumerate(edges):
                rem=K&~(1<<n)
                if (not rem or any(rem&~z==0 for b,z in enumerate(R) if b!=i)
                    or any(rem&~z==0 for b,z in enumerate(C) if b!=j)):
                    localC|=1<<n
            typ=('B' if rr and cc else 'R' if rr else 'C' if cc else
                 'N'+str((localC&K).bit_count()))
            counts['colored placements']+=1
            for otherfree in (False,True):
                # If X contains a P and Y a Q, they each occur in at
                # most one bag of their type: otherwise all three light
                # channels would have to be blocked with <=2 deletions.
                # If the two mixed bags correspond, both deletions must
                # be in them; if crossed, at least one must be in them.
                # Thus the block opposite them must satisfy the cover test.
                # Slot means the P bag whose >=3 remaining vertices are
                # forced in Y. Two witnesses at one tail cannot share a slot.
                slotD=((255 if otherfree else 0) | (255 if d==0 else D if d==1 else 0))
                slotK=localC | (255 if d==0 else 0)
                bucket=data[d,typ,otherfree]
                for pure in poss:
                    rd=rk=rt=0
                    for row in R:
                        if row&pure: continue  # pure Y meets both forced P bags
                        rd+=rank2(row&D,slotD,slotK)
                        rk+=rank2(row&K,slotD,slotK)
                        rt+=rank2(row,slotD,slotK)
                    x=2*(pure&D).bit_count()-d; y=2*(pure&K).bit_count()-k
                    # Maximum weighted mixed matching for either priority
                    # order (rank-greedy for a transversal matroid).
                    bucket.add((x+rd,y+rt-rd)); bucket.add((x+rt-rk,y+rk))
print('bag normalized interiors',nc,'local pattern totals',dict(counts),
      'pure-count histogram (unweighted representatives)',sorted(purehist.items()),
      'max pure',largest,flush=True)

# For each local bag and each edge, if neither locally pure nor assigned a
# mixed slot, it must be pure at the far endpoint. Thus the sum over bags of
# 2*(local pure weight) + (local mixed weight) - (incident weight) is >=0.
# Test all pairs of cross-block signatures, allowing their two ends to
# optimize their local data independently. A negative upper bound excludes.
weights=[(i,j) for i in range(17) for j in range(17) if gcd(i,j)==1]
tally=Counter()
for d in range(9):
    ts=sorted({t for dd,t,f in data if dd==d})
    excluded=[]; survive=[]
    for t,u in combinations_with_replacement(ts,2):
        keys=[(d,t,free(u)),(d,flip(t),free(u)),(d,u,free(t)),(d,flip(u),free(t))]
        if not all(key in data for key in keys):
            excluded.append((t,u,'impossible endpoint signature')); continue
        for i,j in sorted(weights,key=lambda x:(sum(x),x)):
            ub=sum(max(i*x+j*y for x,y in data[key]) for key in keys)
            if ub<0:
                excluded.append((t,u,(i,j,ub))); break
        else: survive.append((t,u))
    tally['excluded']+=len(excluded); tally['unresolved']+=len(survive)
    print('d corresponding / cross',d,8-d,'excluded signature pairs and (weights,upper bound)',excluded,
          'unresolved',survive,flush=True)
print('totals',dict(tally),'seconds',round(monotonic()-start,2))
```
