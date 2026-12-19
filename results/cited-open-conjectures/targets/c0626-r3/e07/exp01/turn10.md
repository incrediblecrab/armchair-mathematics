```python
from collections import Counter
import numpy as np

# One necessary kernel covers all seven splits: pair all odd C4 labels
# and add even-even pairs until there are six pairs. The 12 singletons
# and six pair sums are all in C2^9. Their nine checks and singleton
# parity leave dimension >=8, with 1 in the kernel. Expanded weights
# 4,12,20 are forbidden. By the polar-rank argument this kernel has a
# dimension-5 triply-even subcode containing 1 and respecting the pairs.

# Independently enumerate every such seed by Walsh inversion. Its columns
# are (1,x), x in F2^4. Each nonconstant row has weight 8 or 16, hence
# every nonprincipal Walsh coefficient of the multiplicities is +/-8.
H=np.array([[(-1)**((a&x).bit_count()%2) for x in range(16)]
            for a in range(1,16)],dtype=np.int16)
sign=1-2*((np.arange(32768)[:,None]>>np.arange(15))&1).astype(np.int16)
twice=3+sign@H
assert np.all(twice%2==0)
C=twice//2
seeds=C[(C.min(axis=1)>=0)&((C//2).sum(axis=1)>=6)]
shape=lambda c: tuple(sorted(int(v) for v in c if v))
print("Walsh sign patterns",len(C),"admissible seeds by shape",
      dict(Counter(map(shape,seeds))),flush=True)

# Encode each labeled seed together with a placement of six disjoint
# equal-column pairs. Factor 7 separates multiplicity from pair usage.
def placements(c):
    active=[x for x in range(16) if c[x]>=2]
    suffix=[0]*(len(active)+1)
    for i in reversed(range(len(active))):
        suffix[i]=suffix[i+1]+c[active[i]]//2
    v=bytearray(7*t for t in c)
    def rec(i,left):
        if not left:
            yield bytes(v)
        elif i<len(active):
            x=active[i]
            for t in range(max(0,left-suffix[i+1]),min(left,c[x]//2)+1):
                v[x]+=t
                yield from rec(i+1,left-t)
                v[x]-=t
    yield from rec(0,6)

pending={p for row in seeds for p in placements(list(map(int,row)))}
print("seed/placement configurations before symmetry",len(pending),flush=True)
# These coordinate relabelings generate AGL(4,2): basis rotation and
# swap generate S4; their conjugates give every transvection/translation.
gens=[tuple(f(x) for x in range(16)) for f in (
    lambda x: ((x<<1)&15)|(x>>3),
    lambda x: (x&12)|((x&1)<<1)|((x&2)>>1),
    lambda x: x^((x>>1)&1),
    lambda x: x^1)]
pc=np.array([v.bit_count() for v in range(1<<18)],dtype=np.uint8)

def flats(pat):
    cp=[divmod(t,7) for t in pat]
    X=[x for x,(c,p) in enumerate(cp) for _ in range(p)]
    X += [x for x,(c,p) in enumerate(cp) for _ in range(c-2*p)]
    assert len(X)==18
    V=[0]
    for row in [(1<<18)-1]+[sum(((x>>j)&1)<<i for i,x in enumerate(X))
                             for j in range(4)]:
        V += [s^row for s in V]
    span={0}
    R=[0]
    for j,x in enumerate(X):
        col=16+x
        if col not in span:
            span|={s^col for s in span}
        else:
            R += [r^(1<<j) for r in R]
    assert len(span)==32 and len(R)==8192
    R=np.array(R,dtype=np.int32)
    good=np.ones(len(R),dtype=bool)
    for s in V:
        y=R^s
        w=2*pc[y&63]+pc[y>>6]
        good &= (w%2==0)&(w%8!=4)
    assert good[0]
    g=np.flatnonzero(good)[1:]
    two=three=0
    for a in g:
        for b in g[(a<g)&(g<(a^g))&good[a^g]]:
            ab=a^b
            two+=1
            # The lower half of a 3-space in numeric order is a 2-space.
            # Append the smallest word of its other coset exactly once.
            three+=np.count_nonzero((g>ab)&(g<(g^a))&(g<(g^b))&(g<(g^ab))
                                     &good[g^a]&good[g^b]&good[g^ab])
    return len(g),two,int(three)

summary=Counter()
while pending:
    root=min(pending)
    pending.remove(root)
    stack=[root]
    size=0
    while stack:
        p=stack.pop()
        size+=1
        for perm in gens:
            q=bytes(p[i] for i in perm)
            if q in pending:
                pending.remove(q)
                stack.append(q)
    f=flats(root)
    sh=shape([v//7 for v in root])
    summary[sh,f[2]]+=size
    print("orbit",size,"paired column types",
          [(x,*divmod(t,7)) for x,t in enumerate(root) if t],
          "quotient flats in dimensions 1,2,3:",f,flush=True)
print("indexed configurations by seed shape and dimension-8 extension count:",
      dict(summary),flush=True)
```
