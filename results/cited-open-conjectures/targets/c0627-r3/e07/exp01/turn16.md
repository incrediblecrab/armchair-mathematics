```python
from collections import Counter, defaultdict, deque
from itertools import combinations
from math import comb
from time import monotonic

# Independent short certificates for the two parity-packing steps:
# (i) every 20 distinct parities contain four disjoint planes;
# (ii) in the uniform-direction m=3 branch, removing the ten
# d-pairs leaves a 16-set containing three disjoint planes.
start = monotonic()
def pts(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b
def mask(A):
    return sum(1 << x for x in A)
def planes(s):
    # A plane has three pair-difference directions. Generate it only
    # at the least of the three, directly from the two parallel edges.
    D = defaultdict(list)
    for x,y in combinations(pts(s),2):
        D[x^y].append((x,y))
    return [(1<<a)|(1<<b)|(1<<c)|(1<<e) for d,L in D.items()
            for (a,b),(c,e) in combinations(L,2) if d < min(a^c,a^e)]
def packs(P,k):
    if k==1: return bool(P)
    for i,p in enumerate(P):
        if packs([q for q in P[i+1:] if not p&q],k-1): return True
    return False
def orbit(seed,gens):
    seen={seed}
    q=deque([seed])
    while q:
        s=q.popleft()
        for g in gens:
            v=tuple(sorted(g[x] for x in s))
            if v not in seen:
                seen.add(v)
                q.append(v)
    return seen

Pall=planes((1<<64)-1)
assert len(Pall)==len(set(Pall))==10416
# Recheck exhaustiveness of the two eight-cap types without assuming
# affine rank six: put an affine frame in standard form at each rank.
types={}
for r in range(1,7):
    if comb(8,2)>=1<<r: continue
    F=[0]+[1<<i for i in range(r)]
    for ext in combinations(sorted(set(range(1<<r))-set(F)),8-len(F)):
        R=F+list(ext)
        if planes(mask(R)): continue
        assert r==6 and len(ext)==1
        circuit={ext[0]}|{x for x in F[1:] if x&ext[0]}
        if len(circuit)%2: circuit.add(0)
        types.setdefault(len(circuit),(R,circuit))
assert set(types)=={6,8}

for csize,(R,circ) in sorted(types.items()):
    rm=mask(R)
    P=[p for p in Pall if not p&rm and not packs(planes(p|rm),2)]
    index={p:i for i,p in enumerate(P)}
    maps=[]
    for cell in (sorted(circ),sorted(set(R)-circ)):
        for a,b in zip(cell,cell[1:]):
            def f(x): return b if x==a else a if x==b else x
            g=[f(0)]
            for j in range(6):
                col=f(1<<j)^f(0)
                g += [x^col for x in g]
            assert len(set(g))==64 and all(g[x]==f(x) for x in R)
            maps.append([index[mask(g[x] for x in pts(p))] for p in P])
    remaining=set(range(len(P)))
    marked=set()
    models=[]
    while remaining:
        i=min(remaining)
        remaining.difference_update(x for x, in orbit((i,),maps))
        for j,q in enumerate(P):
            if P[i]&q: continue
            key=tuple(sorted((i,j)))
            if key in marked: continue
            S=rm|P[i]|q
            if packs(planes(S),3): continue
            orb=orbit(key,maps)
            assert not marked.intersection(orb)
            marked.update(orb)
            models.append((S,len(orb)))
    print("cap",R,"nonaugmentable plane pairs",len(marked),
          "orbits",len(models),flush=True)
    for S,size in models:
        h=Counter(x^y for x,y in combinations(pts(S),2))
        # Pairs involving a removed complete d-pair contribute equally
        # to h(e) and h(e^d), for e outside {0,d}. Thus uniformity in
        # the original 36-set requires defect zero here.
        defects=[max(abs(h[e]-h[e^d]) for e in range(1,64) if e!=d)
                 for d in range(1,64) if h[d]==0]
        assert not defects or min(defects)>0
        # No possible disjoint third plane extends this defective
        # 16-set to a defective 20-set. Test ALL disjoint planes,
        # not just ones compatible with the original cap.
        ext=[q for q in Pall if not S&q]
        failed=sum(not packs(planes(S|q),4) for q in ext)
        print("  16-set",list(pts(S)),"marked orbit",size,
              "defects over absent directions",dict(sorted(Counter(defects).items())),
              "20-point extensions checked / defective",len(ext),failed,flush=True)
        assert failed==0

# Minimal matching sizes used in the census. At n=30,32,34 the
# average nonprincipal Walsh square exceeds 16, so some square is
# >=36. If every directional count is <=H, every square is at
# most n-2H+2*(63H-binomial(n,2)), ruling out the floor-average H.
for n in (30,32,34):
    H=(comb(n,2)+62)//63
    E=63*H-comb(n,2)
    print("n",n,"tested common cap H",H,"sum of Walsh squares",
          n*(64-n),">",63*16,"upper bound per square",n-2*H+2*E,"<36")
    assert n*(64-n)>63*16 and n-2*H+2*E<36
print("seconds",round(monotonic()-start,2))
```
