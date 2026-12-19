```python
from itertools import combinations, permutations
from functools import cache
from collections import Counter
from math import comb
from time import monotonic

# Exhaust abstract relative cores with five red lines. Every blue must pass
# through a finite red crossing; every red must pass through a blue crossing.
# No restriction on primal directions, coordinates, or prime sizes here,
# since intermediate private deletions need not preserve prime sizes.
def bits(m):
    while m:
        v=m&-m
        yield v.bit_length()-1
        m^=v

@cache
def parts(m):
    if not m: return ((),)
    v=m&-m; rem=m^v
    out=list(parts(rem)); s=rem
    while s:
        out.extend((v|s,)+p for p in parts(rem^s))
        s=(s-1)&rem
    return tuple(tuple(sorted(p)) for p in out)

a=5; H=1<<a; red=(1<<a)-1; fixed=(H<<1)-1
rpairs=list(combinations(range(a),2))
def pairs(p):
    return sum(1<<j for j,(u,v) in enumerate(rpairs)
               if any(g&(1<<u) and g&(1<<v) for g in p))
allp=(1<<len(rpairs))-1
opts=[(p,pairs(p)) for p in parts(red)]
bins=sorted((p,m) for p,m in opts if p)
perms=[tuple(sum(1<<p[i] for i in bits(m)) for m in range(1<<a))
       for p in permutations(range(a))]

def profiles(b):
    def visit(lo,left,k,sel):
        if left.bit_count()<k: return
        if not k:
            if not left: yield sel
            return
        for j in range(lo,len(bins)):
            p,m=bins[j]
            if m&left==m: yield from visit(j+1,left^m,k-1,sel+(p,))
    seen=set()
    for hp,hm in opts:
        for bp in visit(0,allp^hm,b,()):
            if (hp,bp) in seen: continue
            for t in perms:
                seen.add((tuple(sorted(t[g] for g in hp)),
                          tuple(sorted(tuple(sorted(t[g] for g in p)) for p in bp))))
            yield hp,bp

def loss(k): return comb(k,2)+k-3 if k>=3 else 0
ls=[loss(i) for i in range(20)]
def fails(S,L):
    n=S.bit_count()
    if n<3: return False
    slack=comb(n,2)-3
    for m in L:
        k=(m&S).bit_count()
        if k==n: return False
        slack-=ls[k]
    return slack<0

def search(b,hp,bp,stats):
    bp=tuple(sorted(bp,key=lambda p:(-sum(m.bit_count() for m in p),p)))
    n=1+a+b; allB=(1<<b)-1; E=(1<<n)-1
    # Sites are the five red lines and h. A blue through a red-majority
    # vertex cannot share another blue on any of the reds at that vertex.
    avail=[fixed^sum(p) for p in bp]
    base=[H|g for g in hp]+[g|(1<<(a+1+j)) for j,p in enumerate(bp) for g in p]
    groups=[[] for _ in range(a+1)]
    # At any site a pencil G not containing blue j meets j in |G|
    # distinct vertices. Since each vertex is on one allowed site of j,
    # a group cannot grow past this exact per-outsider bound.
    def place(j):
        if j==b:
            if any(not any(m.bit_count()>=2 for m in groups[i]) for i in range(a)):
                return
            stats["completions"]+=1
            L=base+[(m<<(a+1))|(1<<i) for i,gs in enumerate(groups)
                    for m in gs if m.bit_count()>=2]
            assert all((u&v).bit_count()<=1 for u,v in combinations(L,2))
            for k in range(n,2,-1):
                for om in combinations(range(n),n-k):
                    S=E^sum(1<<i for i in om)
                    if fails(S,L):
                        stats[("Melchior",k)]+=1
                        if stats[("Melchior",k)]==1:
                            print("first obstruction",a,b,k,"flat masks",sorted(L),
                                  "subfamily",S,flush=True)
                        return
            stats["survives"]+=1
            if stats["survives"]<=3: print("SURVIVOR",a,b,sorted(L),flush=True)
            return
        A=tuple(bits(avail[j])); old=(1<<j)-1
        # A blue not on site i is necessarily outside all groups on i.
        # If some previously placed blue is already in a different group
        # at i it too is necessarily an outsider.
        choices={}
        for i in A:
            possible=[]
            for z,m in enumerate(groups[i]):
                g=m|(1<<j)
                mandatory_out=(old&~m)|sum(1<<k for k in range(j+1,b) if not avail[k]>>i&1)
                if all(avail[k].bit_count()>=g.bit_count() for k in bits(mandatory_out)):
                    possible.append((z,m))
            choices[i]=possible
        # Match every previous blue exactly once. Unused sites become new
        # singleton groups, ready to be joined by a later blue.
        def extend(rem,sites,used):
            if rem:
                best=None
                for l in bits(rem):
                    opts=[(i,z,m) for i in sites for z,m in choices[i]
                          if m>>l&1 and m&rem==m]
                    if not opts: return
                    if best is None or len(opts)<len(best): best=opts
                for i,z,m in best:
                    yield from extend(rem^m,sites-{i},used+((i,z),))
            else:
                yield used,sites
        for used,empty in extend(old,set(A),()):
            for i,z in used: groups[i][z]|=1<<j
            for i in empty: groups[i].append(1<<j)
            place(j+1)
            for i in empty: groups[i].pop()
            for i,z in used: groups[i][z]^=1<<j
    place(0)

start=monotonic()
for b in (10,9,8,7,6,5):
    pp=list(profiles(b))
    print("b",b,"red profile orbits",len(pp),flush=True)
    stats=Counter()
    for j,(hp,bp) in enumerate(pp):
        search(b,hp,bp,stats)
        if monotonic()-start>235:
            print("partial profiles",j+1,"of",len(pp),dict(stats),flush=True)
            raise SystemExit
    print("EXHAUSTED (1,5,%d)"%b,dict(stats),"elapsed",round(monotonic()-start,1),flush=True)
```
