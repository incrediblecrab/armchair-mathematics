```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm, prod
import random
from sympy.combinatorics import Permutation, PermutationGroup

# Restrict the Golay-code M24 table to three actual subgroups, then split
# their classes again over geometric stabilizers. No stored tables needed.
n, N = 24, 244823040
I, pad = bytes(range(n)), bytes(256-n)
ALL = (1<<n)-1
def mul(p,q):
    return q.translate(p+pad)
def inv(p):
    z = bytearray(n)
    for i,j in enumerate(p):
        z[j] = i
    return bytes(z)
def mask(xs):
    return sum(1<<j for j in xs)
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b
def move(p,x):
    return mask(p[i] for i in bits(x))
@lru_cache(maxsize=2048)
def moves(p):
    return tuple(tuple(move(p,b<<(8*i)) for b in range(256)) for i in range(3))
def mapper(p,ordered=False):
    a,b,c = moves(p)
    def f(z):
        t = tuple(a[m&255]|b[(m>>8)&255]|c[m>>16] for m in z)
        return t if ordered or len(t)==1 else tuple(sorted(t))
    return f
def cycles(p):
    unseen = set(range(n))
    out = []
    while unseen:
        j = min(unseen)
        c = []
        while j in unseen:
            unseen.remove(j)
            c.append(j)
            j = p[j]
        out.append(c)
    return sorted(out,key=lambda c:-len(c))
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
def pg(gs):
    return PermutationGroup([Permutation(list(p)) for p in gs])

poly = mask([11,9,7,6,5,1,0])
basis = [(poly<<i)|(1<<23) for i in range(12)]
code = {0}
for b in basis:
    code |= {x^b for x in code}
octads = sorted(x for x in code if x.bit_count()==8)
dods = sorted(x for x in code if x.bit_count()==12)
O = octads[0]
outside = list(bits(ALL^O))
labels = [0]*16
for B in octads:
    if O&B:
        continue
    trial = [2*v+((B>>i)&1) for i,v in zip(outside,labels)]
    if len(set(trial))==2*len(set(labels)):
        labels = trial
    if len(set(labels))==16:
        break
T = bytearray(I)
for i,v in zip(outside,labels):
    T[i] = outside[labels.index(v^1)]
gens = [bytes(list(range(1,23))+[0,23]),
        bytes([23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0]), bytes(T)]
assert all(move(p,x) in code for p in gens for x in basis)
G = pg(gens)
assert G.order()==N

def reduced(candidates,target):
    if target==1:
        return []
    keep,K = [],None
    for z in candidates:
        if z==I:
            continue
        zz = Permutation(list(z))
        if K is not None and K.contains(zz):
            continue
        keep.append(z)
        K = pg(keep)
        k = int(K.order())
        assert target%k==0
        if k==target:
            return keep
    raise AssertionError(("generators incomplete",target))

def chain(seq):
    _, strong = G.schreier_sims_incremental(base=seq)
    active = [bytes(h(i) for i in range(n)) for h in strong if not h.is_Identity]
    out = []
    for i in seq:
        if not active:
            break
        trans,q = {i:I},[i]
        for j in q:
            for a in active:
                k = a[j]
                if k not in trans:
                    trans[k] = mul(a,trans[j])
                    q.append(k)
        out.append((i,list(trans.items())))
        active = [a for a in active if a[i]==i]
    assert not active and prod(len(t) for _,t in out)==N
    return out

def normalizer(g):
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
    d = lcm(*(len(c) for c in cs))
    units = [k for k in range(1,d) if gcd(k,d)==1]
    realized = 1+sum(next(solutions(k),None) is not None for k in units if k!=1)
    assert len(units)%realized==0
    return len(C),len(units)//realized,reduced(C,len(C))

rng = random.Random(240325)
steps = gens+[inv(s) for s in gens]
reps,p = {shape(I):I},I
for _ in range(5000):
    p = mul(rng.choice(steps),p)
    s = shape(p)
    if s not in reps:
        q = I
        for _ in range(lcm(*s)):
            q = mul(p,q)
            reps.setdefault(shape(q),q)
table = []
for s,g in sorted(reps.items(),key=lambda z:(lcm(*z[0]),z[0])):
    cz,m,gs = (N,1,gens) if g==I else normalizer(g)
    table.append((g,cz,m,gs))
assert sum((N//cz)*m for _,cz,m,_ in table)==N

def transversal(seed,gs,ordered):
    funcs = [(s,mapper(s,ordered)) for s in gs]
    trans,q = {seed:I},[seed]
    for z in q:
        for s,f in funcs:
            y = f(z)
            if y not in trans:
                trans[y] = mul(s,trans[z])
                q.append(y)
    return trans
def stabgens(trans,gs,size,ordered):
    funcs = [(s,mapper(s,ordered)) for s in gs]
    back = {z:inv(t) for z,t in trans.items()}
    return reduced((mul(back[f(z)],mul(s,t)) for z,t in trans.items()
                    for s,f in funcs),size)

families = {}
for k in range(1,5):
    families[f"{k}-sets"] = {(mask(c),) for c in combinations(range(n),k)}
families["octads"] = {(x,) for x in octads}
families["dodecads"] = {(x,) for x in dods}
families["dodecad pairs"] = {tuple(sorted((x,ALL^x))) for x in dods}
four = defaultdict(list)
for B in octads:
    for c in combinations(bits(B),4):
        t = mask(c)
        four[t].append(B^t)
families["sextets"] = {tuple(sorted([t]+v)) for t,v in four.items()}
families["trios"] = {tuple(sorted((x,y,ALL^x^y))) for x,y in combinations(octads,2)
                     if not x&y}

cases = [
    ("M12",(dods[0],),95040,{12,66,132,144,220,396,495}),
    ("M22",(1,2),443520,{22,77,176,231,330,616,672}),
    ("M23",(1,),10200960,{23,253,506,1288,40320}),
]
for name,base,Bsize,degrees in cases:
    ordered = len(base)==2
    tr = transversal(base,gens,ordered)
    assert len(tr)*Bsize==N
    Bgens = stabgens(tr,gens,Bsize,ordered)
    Btab = []
    for g,cz,m,cgens in table:
        if g==I:
            Btab.append((I,1,1,Bgens))
            continue
        f = mapper(g,ordered)
        fixed = {z for z in tr if f(z)==z}
        while fixed:
            z = min(fixed)
            orb = transversal(z,cgens,ordered)
            assert orb.keys()<=fixed
            fixed.difference_update(orb)
            zc,rem = divmod(cz,len(orb))
            assert rem==0 and Bsize%zc==0
            cgs = stabgens(orb,cgens,zc,ordered)
            t,u = tr[z],inv(tr[z])
            conj = lambda h:mul(u,mul(h,t))
            h = conj(g)
            assert mapper(h,ordered)(base)==base
            Btab.append((h,Bsize//zc,m,[conj(a) for a in cgs]))
    assert sum(sz*m for h,sz,m,cgs in Btab)==Bsize
    amb = defaultdict(list)
    for h,sz,m,cgs in Btab:
        amb[lcm(*shape(h))].extend([sz]*m)
    print(name,"ordinary classes",sum(len(v) for v in amb.values()),
          "certified total",sum(map(sum,amb.values())),flush=True)

    def sieve(counts):
        return sum(sum(sorted(v)[:max(0,len(v)-counts[d])]) for d,v in amb.items())
    results = defaultdict(list)
    for label,omega in families.items():
        remaining = set(omega)
        while remaining:
            root = min(remaining)
            orbit = set(transversal(root,Bgens,False))
            assert orbit<=remaining
            remaining-=orbit
            degree = len(orbit)
            if degree not in degrees:
                continue
            counts = Counter()
            D,incidence,miss = 0,0,[]
            for h,sz,m,cgs in Btab:
                d = lcm(*shape(h))
                f = mapper(h)
                fixed = {x for x in orbit if f(x)==x}
                incidence += sz*m*len(fixed)
                if not fixed:
                    D += sz*m
                    miss.append((h.hex(),d,sz,m))
                else:
                    while fixed:
                        part = transversal(next(iter(fixed)),cgs,False)
                        assert part.keys()<=fixed
                        fixed.difference_update(part)
                        counts[d] += m
            L = sieve(counts)
            assert incidence==Bsize and L<=D
            results[(degree,L,D)].append((label,root))
            if 325*D<89*Bsize:
                print("STRICT HIT",name,label,"base",base,"stabilized object",root,
                      "degree",degree,"D",D,"missed (rep hex,order,size,multiplicity)",
                      miss,"325D-89|G|",325*D-89*Bsize,flush=True)
    for (degree,L,D),objects in sorted(results.items()):
        print(name,"degree",degree,"first object",objects[0],"sieve L",L,
              "D",D,"delta",Fraction(D,Bsize),"325D-89|G|",325*D-89*Bsize,flush=True)

    # These abstract class counts give valid lower bounds for every embedding.
    extra = []
    if name in ("M12","M22"):
        extra.append(("PSL2(11)",660,Counter({1:1,2:1,3:1,5:2,6:1,11:2})))
    if name=="M23":
        extra.append(("23:11",253,Counter({1:1,11:10,23:2})))
    for desc,Ksize,ct in extra:
        L = sieve(ct)
        print(name,desc,"degree",Bsize//Ksize,"sieve L",L,"lower",Fraction(L,Bsize),
              "325L-89|G|",325*L-89*Bsize,
              "EXCLUDED" if 325*L>=89*Bsize else "UNRESOLVED",flush=True)
    handled = {i for i,_,_ in results}|{Bsize//s for _,s,_ in extra}
    for degree in sorted(degrees-handled):
        Ksize,rem = divmod(Bsize,degree)
        assert not rem
        L = sum(sum(v) for d,v in amb.items() if Ksize%d)
        print(name,"remaining index",degree,"order-divisibility lower",Fraction(L,Bsize),
              "325L-89|G|",325*L-89*Bsize,
              "EXCLUDED" if 325*L>=89*Bsize else "UNRESOLVED",flush=True)
```
