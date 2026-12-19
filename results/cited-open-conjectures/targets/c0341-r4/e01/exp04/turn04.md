```python
from itertools import product, combinations, permutations
from collections import Counter
from pysat.solvers import Solver

# Exhaust a different mesh regime: exactly one or two length-2 edges
# on the 2x2x1 cuboid, and ARBITRARILY MANY length-3 edges. Increasing
# 1 to 3 preserves every endpoint (5:2) coloring, since disjoint pairs
# are unequal. Thus only inclusion-minimal repairs of base 5-cycles
# need testing. Do not prescribe either port's law in advance.
D = (2,2,1)
V = list(product(*(range(d+1) for d in D)))
def sh(p,a):
    return tuple(x+(j==a) for j,x in enumerate(p))
F = []
for a,b in combinations(range(3),2):
    k = 3-a-b
    for p in V:
        if p[a]<D[a] and p[b]<D[b] and p[k] in (0,D[k]):
            F.append(tuple(V.index(q) for q in (p,sh(p,a),sh(sh(p,a),b),sh(p,b))))
def edge(u,v):
    return tuple(sorted((u,v)))
E = sorted({edge(f[i],f[(i+1)%4]) for f in F for i in range(4)})
FM = [sum(1<<E.index(edge(f[i],f[(i+1)%4])) for i in range(4)) for f in F]
N = [set() for _ in V]
for u,v in E:
    N[u].add(v)
    N[v].add(u)
assert {frozenset((u,v,x,y)) for u,v in combinations(range(len(V)),2)
        for x,y in combinations(N[u]&N[v],2)} == set(map(frozenset,F))
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
autos = []
for pi in permutations(range(3)):
    if tuple(D[i] for i in pi)!=D:
        continue
    for fl in product(range(2),repeat=3):
        h = [V.index(tuple(D[j]-p[i] if fl[j] else p[i] for j,i in enumerate(pi))) for p in V]
        autos.append(tuple(1<<E.index(edge(h[u],h[v])) for u,v in E))
def image(m,h):
    return sum(h[i] for i in bits(m))
def repairs(even):
    # A base square with precisely one even-length edge must have a
    # length-3 edge. All other base cycles already have length >=6.
    needs = [f & ~even for f in FM if (f&even).bit_count()==1]
    pool = {0}
    for n in needs:
        pool = {x|t for x in pool for t in ([0] if x&n else [1<<j for j in bits(n)])}
        pool = {x for x in pool if not any((x^(1<<j)) in pool for j in bits(x))
                and all(any((x & q)==1<<j for q in needs) for j in bits(x))}
    # Independent exhaustive enumeration by choosing one repair per face,
    # then enforce inclusion-minimality only after satisfying every face.
    raw = {sum(1<<j for j in set(sel)) for sel in product(*(list(bits(n)) for n in needs))}
    minimal = {x for x in raw if all(any((x&q)==1<<j for q in needs) for j in bits(x))}
    assert pool==minimal
    return sorted(minimal)

C = list(combinations(range(5),2))
P = lambda u,c: 1+5*u+c
eq = lambda i,t: 1+5*len(V)+2*i+t
base = []
for u in range(len(V)):
    base.extend([P(u,c) for c in range(5) if c!=i] for i in range(5))
    base.extend([-P(u,c) for c in t] for t in combinations(range(5),3))
for i,f in enumerate(F):
    for t,(u,v) in enumerate(((f[0],f[2]),(f[1],f[3]))):
        e = eq(i,t)
        base.extend([-e,-P(u,c),P(v,c)] for c in range(5))
        base.extend([-P(u,a),-P(u,b),-P(v,a),-P(v,b),e] for a,b in C)
W = (((0,1),(2,3),(0,1),(2,3)),
     ((0,1),(2,3),(0,4),(2,3)),
     ((0,1),(2,3),(0,1),(2,4)))
pin = {(i,s):[P(u,c) for u,cs in zip(f,W[s]) for c in cs]
       for i,f in enumerate(F) for s in range(3)}
state = {(i,s):[eq(i,0)*(-1 if s==1 else 1),eq(i,1)*(-1 if s==2 else 1)]
         for i in range(len(F)) for s in range(3)}
ec = []
for u,v in E:
    ec.append(( [[-P(u,c),-P(v,c)] for c in range(5)],
                [[-P(u,a),-P(u,b),P(v,a),P(v,b)] for a,b in C],
                [[-P(u,a),-P(u,b),-P(v,a),-P(v,b)] for a,b in C] ))

def portrels(even,long):
    intact = [i for i,f in enumerate(FM) if not f&(even|long)]
    pairs = [(i,j) for i,j in combinations(intact,2) if not set(F[i])&set(F[j])]
    cap = {i:0 for i in intact}
    block = {p:0 for p in pairs}
    qs = 0
    with Solver(name='g4',bootstrap_with=base) as s:
        for j in range(len(E)):
            s.append_formula(ec[j][1 if even>>j&1 else 2 if long>>j&1 else 0])
        def solve(ass):
            nonlocal qs
            qs += 1
            if not s.solve(assumptions=ass):
                return False
            M = set(s.get_model())
            word = [sum(1<<c for c in range(5) if P(u,c) in M) for u in range(len(V))]
            assert all(p.bit_count()==2 for p in word)
            assert all((bool(word[u]&word[v]) if even>>e&1 else
                        word[u]!=word[v] if long>>e&1 else not word[u]&word[v])
                       for e,(u,v) in enumerate(E))
            ty = {}
            for i in intact:
                p,q,r,t = (word[u] for u in F[i])
                a = int(p!=r)+2*int(q!=t)
                assert a<3
                ty[i]=a
                cap[i] |= 1<<a
            for i,j in pairs:
                if ty[i] and ty[j]:
                    block[i,j] |= 1<<(2*(ty[i]-1)+ty[j]-1)
            return True
        for i,j in pairs:
            for a,b in product((1,2),repeat=2):
                k = 1<<(2*(a-1)+b-1)
                if not block[i,j]&k and solve(pin[i,a]+state[j,b]):
                    assert block[i,j]&k
        for i in intact:
            for a in range(3):
                if not cap[i]>>a&1 and solve(pin[i,a]):
                    assert cap[i]>>a&1
    return cap,block,qs

for size in (1,2):
    done=set()
    raw=orb=queries=0
    caps,blocks=Counter(),Counter()
    examples={}
    for chosen in combinations(range(len(E)),size):
        ev=sum(1<<i for i in chosen)
        if ev in done:
            continue
        evorb={image(ev,h) for h in autos}
        done.update(evorb)
        stab=[h for h in autos if image(ev,h)==ev]
        skip=set()
        for lo in repairs(ev):
            if lo in skip:
                continue
            lorb={image(lo,h) for h in stab}
            skip.update(lorb)
            raw+=len(evorb)*len(lorb)
            orb+=1
            cap,block,q=portrels(ev,lo)
            queries+=q
            for i,m in cap.items():
                caps[m]+=1
                examples.setdefault(('cap',m),(hex(ev),hex(lo),i))
            for (i,j),m in block.items():
                blocks[m]+=1
                examples.setdefault(('block',m),(hex(ev),hex(lo),i,j))
    print("length-2 edges, labeled minimal repairs, orbits, SAT queries:",size,raw,orb,queries,flush=True)
    print("cap A,B,C availability bitmask histogram:",sorted(caps.items()),flush=True)
    print("block BB,BC,CB,CC availability bitmask histogram:",sorted(blocks.items()),flush=True)
    print("missing common-law cap or missing perfect matching:",
          [(k,v) for k,v in sorted(examples.items())
           if (k[0]=='cap' and k[1]&6!=6) or
              (k[0]=='block' and k[1]&9!=9 and k[1]&6!=6)],flush=True)
    print("examples of proper block subrelations and restricted caps:",
          [(k,v) for k,v in sorted(examples.items()) if k not in [('cap',7),('block',15)]],flush=True)
```
