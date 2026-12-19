```python
from itertools import permutations, combinations
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from random import Random

# Beyond the pointwise two-outside-label test: enforce every size-55
# fifth-marker row, without identifying any of the twelve marker copies.
# Use an actual set of centers, so partition, bounds and double counts hold
# simultaneously. Check packing against every pinned center, even off-target.
I = bytes(range(16))
A = tuple(range(4))
U = tuple(range(4,16))
edges = list(combinations(U,2))
T = list(combinations(range(16),2))
W = [(0,)+s for s in permutations((1,2,3))]

def cyc(w):
    g=bytearray(I)
    for i,j in zip(w,w[1:]+w[:1]): g[i]=j
    return bytes(g)

def swap(g,i,j):
    a=bytearray(g); a[i],a[j]=a[j],a[i]
    return bytes(a)

def ins(g,i,p):
    a=bytearray(g); a[i],a[p]=p,a[i]
    return bytes(a)

def parity(s):
    return sum(a>b for a,b in combinations(s,2))%2

base=[[bytes(s)+I[4:] for s in permutations(A) if parity(s)==j] for j in (0,1)]
low=set()
for k in range(3):
    for u in combinations(U,k):
        v=A+u
        for s in permutations(v):
            if not parity(s) or any(p==q for p,q in zip(u,s[4:])): continue
            g=bytearray(I)
            for i,j in zip(v,s): g[i]=j
            low.add(bytes(g))
S={h:{ins(h,i,p):(i,p) for i in A for p in U} for h in base[0]}
B={h:{swap(h,*e):e for e in edges} for h in base[0]}
special_low=set(g for h in base[0] for g in (*S[h],*B[h]))
generic=sorted(g for g in low-special_low if any(g[p]!=p for p in U))
assert len(generic)==15840

# The only new shape at cap 55 is h with p inserted after i and a
# disjoint exterior swap. For fixed (h,i,p) all 55 swaps form ONE
# fifth-marker conjugacy orbit, with the fifth marker equal to p.
high={}
for h in base[1]:
    for i in A:
        for p in U:
            u=ins(h,i,p)
            for e in edges:
                if p not in e: high[swap(u,*e)]=(h,i,p)
assert len(high)==12*4*12*55
target=low|high.keys()

@lru_cache(maxsize=160000)
def hits(g):
    u=[p for p in U if g[p]!=p]
    if len(u)<=3: ts=T
    elif len(u)<=5: ts=sorted({tuple(sorted((p,g.index(p)))) for p in u})
    else: ts=()
    return tuple(v for i,j in ts if (v:=swap(g,i,j)) in target)

tri=[]
for h in base[1]:
    for a,b,c in combinations(A,3):
        for p,q,r in permutations(U,3):
            g=ins(ins(ins(h,a,p),b,q),c,r)
            # Deleting one inserted label gives precisely three generic
            # rows. No exterior 2-cycle can be split off: the three
            # insertions have distinct marked predecessors.
            rr=(ins(ins(h,b,q),c,r),ins(ins(h,a,p),c,r),ins(ins(h,a,p),b,q))
            tri.append((g,rr))
Random(184761).shuffle(tri)
assert all(set(hits(g))==set(rr) for g,rr in tri[::97])

def solve(spec):
    seed=[I]+[swap(cyc(w),*v) if v[0]>=4 else ins(cyc(w),*v)
              for w,v in zip(W,spec)]
    def far(g,h):
        return sum(a!=b for a,b in zip(g,h))>4
    assert all(far(g,h) for g,h in combinations(seed,2))
    E=set()
    covered=set()
    tot=Counter()
    roles=Counter()
    def safe(g):
        return all(far(g,h) for h in seed)
    def take(g,role):
        assert g not in E
        rr=hits(g)
        assert rr
        for r in rr:
            if r in low:
                assert r not in covered
                covered.add(r)
            else: tot[high[r]]+=1
        E.add(g); roles[role]+=1
    for g in seed: take(g,"pin")

    single_points={v[1] for v in spec if v[0]<4}
    reserved={v for v in spec if v[0]>=4}
    for h in base[0]:
        ss=set(S[h])-covered
        bb=set(B[h])-covered
        if (len(ss)+len(bb))%2:
            for p,q in edges:
                if {p,q}&single_points or (p,q) in reserved: continue
                g=ins(ins(h,0,p),p,q)
                if safe(g) and not any(r in covered for r in hits(g)):
                    take(g,"parity"); reserved.add((p,q));break
            else: raise AssertionError("no parity repair")
            ss-=covered; bb-=covered

        # Leave equally many edge and insertion rows. A pair of
        # vertex-disjoint edges is covered by their product times h.
        while len(bb)>len(ss):
            found=False
            for a,b in combinations(sorted(bb),2):
                e,f=B[h][a],B[h][b]
                if not set(e).isdisjoint(f): continue
                g=swap(a,*f)
                if not safe(g): continue
                take(g,"edgepair"); bb.remove(a); bb.remove(b)
                found=True;break
            assert found
        assert len(bb)==len(ss)
        adj={}
        for a in ss:
            p=S[h][a][1]
            adj[a]=[b for b in sorted(bb) if p not in B[h][b] and safe(swap(a,*B[h][b]))]
        mate={}
        def augment(a,seen):
            for b in adj[a]:
                if b in seen: continue
                seen.add(b)
                if b not in mate or augment(mate[b],seen):
                    mate[b]=a; return True
            return False
        for a in sorted(ss): assert augment(a,set())
        for b,a in sorted(mate.items()): take(swap(a,*B[h][b]),"mixedpair")

    for g,rr in tri:
        if all(r not in covered for r in rr) and safe(g):
            take(g,"triangle")
    for r in generic:
        if r in covered: continue
        for e in edges:
            if not all(r[p]==p for p in e):continue
            g=swap(r,*e)
            if safe(g):break
        else: raise AssertionError("no private low center")
        take(g,"private")
    assert covered==low

    keys=sorted(set(high.values()))
    before=Counter(55-tot[k] for k in keys)
    print("  residual high-orbit range before correction:",min(before),max(before),
          "negative or unit residuals:",sum(v for d,v in before.items() if d<0 or d==1),
          flush=True)
    if min(before)<0 or before[1]: return

    # These corrections never touch a low row. A pure 3-cycle plus one
    # insertion hits three members of just one high orbit. Two disjoint
    # pure swaps plus one insertion hit two members of just one high orbit.
    for k in keys:
        h,i,p=k
        u=ins(h,i,p); free=[q for q in U if q!=p]
        if (55-tot[k])%2:
            for a,b,c in combinations(free,3):
                g=bytearray(u);g[a],g[b],g[c]=b,c,a;g=bytes(g)
                if safe(g):
                    assert [high[r] for r in hits(g)]==[k]*3
                    take(g,"high3");break
            else:raise AssertionError("no high triple")
        for a,b,c,d in combinations(free,4):
            if tot[k]==55:break
            g=swap(swap(u,a,b),c,d)
            if safe(g):
                assert [high[r] for r in hits(g)]==[k]*2
                take(g,"high2")
        assert tot[k]==55

    # Independent row sums, explicitly multiplying each center on the
    # left by each transposition able to reach either target.
    tally=Counter(r for g in E for r in hits(g))
    agg=Counter()
    for r,k in high.items(): agg[k]+=tally[r]
    assert all(tally[r]==1 for r in low) and all(agg[k]==55 for k in keys)
    assert all(safe(g) for g in E-set(seed))
    print("  EXACT",len(E),"centers;",dict(roles),"high point multiplicity",
          (min(tally[r] for r in high),max(tally[r] for r in high)),
          "SHA256",sha256(b''.join(sorted(E))).hexdigest(),flush=True)

print("pointwise odd rows:",len(low),"additional fifth-marker size-55 rows:",len(set(high.values())),flush=True)
cases=[("disjoint "+str(s),[(0,4+i) if i<s else (4+s+2*(i-s),5+s+2*(i-s))
                             for i in range(6)]) for s in range(7)]
cases.extend([("star",[(4,5+i) for i in range(6)]),
              ("K4",list(combinations(range(4,8),2))),
              ("shared singleton four",[(0,4),(3,4),(0,7),(2,4),(0,9),(1,4)])])
for name,spec in cases:
    print(name,spec,flush=True)
    solve(spec)
```
