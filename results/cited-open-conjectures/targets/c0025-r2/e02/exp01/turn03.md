```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
import random
from sympy.combinatorics import Permutation, PermutationGroup

# Construct M24 as automorphisms of the extended binary Golay code.
n = 24
I = bytes(range(n))
pad = bytes(256-n)
ALL = (1<<n)-1
def mul(p,q):
    return q.translate(p+pad)
def inv(p):
    q = bytearray(n)
    for i,j in enumerate(p):
        q[j] = i
    return bytes(q)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m -= t
def mask(it):
    return sum(1<<i for i in it)
def move(p,m):
    return mask(p[i] for i in bits(m))
def closure(gens):
    S, Q = {I}, [I]
    for x in Q:
        for a in gens:
            y = mul(a,x)
            if y not in S:
                S.add(y)
                Q.append(y)
    return S

poly = mask([11,9,7,6,5,1,0])
basis = [(poly<<i) | (1<<23) for i in range(12)]
code = {0}
for b in basis:
    code |= {x^b for x in code}
octads = sorted(x for x in code if x.bit_count()==8)
dodecads = sorted(x for x in code if x.bit_count()==12)
assert (len(code),len(octads),len(dodecads)) == (4096,759,2576)
O = octads[0]
outside = list(bits(ALL^O))
labels = [0]*16
for B in octads:
    if O&B:
        continue
    trial = [2*v+((B>>i)&1) for i,v in zip(outside,labels)]
    if len(set(trial)) == 2*len(set(labels)):
        labels = trial
    if len(set(labels))==16:
        break
assert len(set(labels))==16
T = bytearray(I)
for i,v in zip(outside,labels):
    T[i] = outside[labels.index(v^1)]
a = bytes(list(range(1,23))+[0,23])
b = bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0])
gens = [a,b,bytes(T)]
assert all(move(p,x) in code for p in gens for x in basis)
G = PermutationGroup([Permutation(list(p)) for p in gens])
N = int(G.order())
assert N == 244823040
psl = closure([a,b])
assert len(psl)==6072

def cycles(p):
    seen = set()
    out = []
    for i in range(n):
        if i not in seen:
            c = []
            j = i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = p[j]
            out.append(c)
    return sorted(out, key=lambda c:-len(c))
def shape(p):
    return tuple(map(len,cycles(p)))
def power(p,k):
    q = I
    while k:
        if k&1:
            q = mul(p,q)
        p = mul(p,p)
        k //= 2
    return q

# Find candidate rational-class representatives. Their normalizers, not
# sampling frequencies, will certify that none have been omitted.
rng = random.Random(240325)
steps = gens + [inv(p) for p in gens]
reps = {shape(I):I}
p = I
for _ in range(5000):
    p = mul(rng.choice(steps),p)
    s = shape(p)
    if s not in reps:
        q = I
        for j in range(lcm(*s)):
            q = mul(p,q)
            reps.setdefault(shape(q),q)

def chain(seq):
    _, strong = G.schreier_sims_incremental(base=list(seq))
    active = [bytes(h(i) for i in range(n)) for h in strong if not h.is_Identity]
    out = []
    for i in seq:
        if not active:
            break
        trans = {i:I}
        todo = [i]
        for j in todo:
            for a in active:
                k = a[j]
                if k not in trans:
                    trans[k] = mul(a,trans[j])
                    todo.append(k)
        out.append((i,list(trans.items())))
        active = [a for a in active if a[i]==i]
    assert not active
    from math import prod
    assert prod(len(t) for _,t in out)==N
    return out

def normalizer_data(g):
    cs = cycles(g)
    seq = sum(cs,[])
    lens = {i:len(c) for c in cs for i in c}
    prev = inv(g)
    levels = chain(seq)
    def solutions(k):
        h = power(g,k)
        def walk(j,p):
            if j==len(levels):
                if mul(p,g)==mul(h,p):
                    yield p
                return
            i,trans = levels[j]
            forced = h[p[prev[i]]] if prev[i] in seq[:j] else None
            for v,t in trans:
                w = p[v]
                if lens[w]==lens[i] and (forced is None or forced==w):
                    yield from walk(j+1,mul(p,t))
        return walk(0,I)
    C = list(solutions(1))
    assert C and N%len(C)==0
    d = lcm(*(len(c) for c in cs))
    units = [k for k in range(1,d) if gcd(k,d)==1]
    realized = 1+sum(next(solutions(k),None) is not None for k in units if k!=1)
    assert len(units)%realized==0
    Cgens, K = [], {I}
    for c in C:
        if c not in K:
            Cgens.append(c)
            K = closure(Cgens)
        if len(K)==len(C):
            break
    assert K==set(C)
    return N//len(C),len(units)//realized,Cgens

table = []
for s,g in sorted(reps.items(),key=lambda z:(lcm(*z[0]),z[0])):
    size,multiplicity,Cgens = (1,1,gens) if g==I else normalizer_data(g)
    table.append((s,g,size,multiplicity,Cgens))
total = sum(sz*r for _,_,sz,r,_ in table)
print("M24 rational shapes / ordinary classes / certified mass:",
      len(table),sum(r for _,_,_,r,_ in table),total,"of",N,flush=True)
assert total==N

def singles(xs):
    return {(x,) for x in xs}
actions = {
    "points": singles(1<<i for i in range(n)),
    "pairs": singles(mask(c) for c in combinations(range(n),2)),
    "octads": singles(octads),
    "complementary dodecads": {tuple(sorted((x,ALL^x))) for x in dodecads},
    "triples": singles(mask(c) for c in combinations(range(n),3)),
}
four = defaultdict(list)
for B in octads:
    for c in combinations(bits(B),4):
        t = mask(c)
        four[t].append(B^t)
sextets = {tuple(sorted([t]+us)) for t,us in four.items()}
trios = {tuple(sorted((x,y,ALL^x^y))) for x,y in combinations(octads,2) if not x&y}
assert len(sextets)==1771 and all(len(z)==6 and sum(z)==ALL for z in sextets)
assert len(trios)==3795 and all(z[2] in code for z in trios)
actions.update(sextets=sextets,trios=trios)

@lru_cache(None)
def chunks(p):
    return tuple(tuple(move(p,b<<(8*i)) for b in range(256)) for i in range(3))
def mapper(p):
    A,B,C = chunks(p)
    def image(obj):
        return tuple(sorted(A[x&255]|B[(x>>8)&255]|C[x>>16] for x in obj))
    return image

ambient = defaultdict(list)
for s,g,sz,r,Cgens in table:
    ambient[lcm(*s)].extend([sz]*r)
def sieve(counts):
    return sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in ambient.items())

for name,omega in sorted(actions.items(),key=lambda kv:len(kv[1])):
    seed = min(omega)
    visited, queue = {seed}, [seed]
    moves = list(map(mapper,gens))
    for obj in queue:
        for f in moves:
            y = f(obj)
            if y not in visited:
                visited.add(y)
                queue.append(y)
    assert visited==omega
    hc = Counter()
    D, incidence = 0,0
    missed = []
    for s,g,sz,r,Cgens in table:
        d = lcm(*s)
        f = mapper(g)
        fixed = {x for x in omega if f(x)==x}
        incidence += len(fixed)*sz*r
        if not fixed:
            D += sz*r
            missed.append((s,sz,r))
            continue
        # H-classes above g^G correspond to C_G(g)-orbits on Fix(g).
        # Coprime powers have the same fixed set and centralizer.
        cmoves = list(map(mapper,Cgens))
        while fixed:
            queue = [fixed.pop()]
            for x in queue:
                for t in cmoves:
                    y = t(x)
                    if y in fixed:
                        fixed.remove(y)
                        queue.append(y)
            hc[d] += r
    assert incidence==N
    L = sieve(hc)
    assert L<=D
    print(name,"degree",len(omega),"|H|",N//len(omega),"sieve L",L,
          "D",D,"delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
    if 325*D<=89*N:
        print("missed (cycle lengths,ordinary class size,multiplicity)",missed)

# This is the actual projective-line embedding, not a possible class fusion.
pshapes = {shape(p) for p in psl}
D = sum(sz*r for s,_,sz,r,_ in table if s not in pshapes)
# In PSL2(23), each nonidentity split/nonsplit torus class is a pair
# of inverse parameters, except the involution; there are two unipotent classes.
pscounts = Counter({1:1,23:2})
for t in (11,12):
    for j in range(1,t//2+1):
        pscounts[t//gcd(t,j)] += 1
L = sieve(pscounts)
assert L<=D
print("PSL2(23)","degree",N//len(psl),"sieve L",L,"D",D,
      "delta",Fraction(D,N),"325D-89|G|",325*D-89*N)
L = sieve(Counter({1:1,2:1,3:1,4:1,7:2}))
print("Any PSL2(7) embedding: sieve L",L,"lower bound",Fraction(L,N),
      "325L-89|G|",325*L-89*N)
```
