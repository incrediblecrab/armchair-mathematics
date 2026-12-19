```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, lcm, prod

# Turn 1's full-orthogonal unipotent rows. Key is signed dimension.
# Each entry is (non-singleton Jordan blocks, quadratic-form tag, |C_O|).
raw = {
 0: "0/0/1",
 -2: "0/0/6", 2: "0/0/2",
 -4: "0/0/120 22/193/8",
 4: "0/0/72 22/28/12 22/2b/8",
 -6: "0/0/51840 22/28/1152 22/2b/192 24/3c223/16 33/c32e0/96",
 6: "0/0/40320 22/28/384 22/2b/192 24/3c003/16 33/3220/32",
 8: ("0/0/348364800 22/28/221184 22/2b/92160 24/3c003/384 "
     "33/3220/1024 33/c32e0/9216 2222/442080/46080 2222/442083/6144 "
     "26/1dd100103/64 26/3d100003/64 44/14c2080/192 44/14c2788/128"),
 -10: ("0/0/50030759116800 22/28/2548039680 22/2b/743178240 "
       "24/3c003/184320 33/3220/983040 33/c32e0/1769472 "
       "2222/442080/70778880 2222/442083/2359296 "
       "26/1dd100003/1536 26/3d100003/1536 44/14c2080/18432 "
       "44/14c2788/12288 44/1e1884708/4096 2224/f000010420203/12288 "
       "2233/c880001a4243/49152 2233/30cb8000000808/294912 "
       "28/ef72304000003/128 28/1fa304000403/128 "
       "46/ee88000001c08/256 55/f0079433a2200/1536")
}
U = {}
for b, data in raw.items():
    rows = []
    for item in data.split():
        shape, tag, c = item.split("/")
        p = () if shape == "0" else tuple(map(int,shape))
        full = (1,)*(abs(b)-sum(p)) + p
        rows.append((full, tag, int(c)))
    U[b] = rows

hit_tags = set("0 28 c32e0 442080 14c2080 30cb8000000808 f0079433a2200".split())
G = U[-10][0][2]//2
def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo,n+1):
        for p in partitions(n-i,i):
            yield (i,)+p

# Order of the unipotent centralizer for a partition in GL or U.
def local_c(p, q, unitary):
    mult = Counter(p)
    e = sum(min(a,b) for a in p for b in p)
    e -= sum(m*(m+1)//2 for m in mult.values())
    eps = -1 if unitary else 1
    return q**e * prod(q**j-eps**j for m in mult.values() for j in range(1,m+1))

def order2part(p):
    return 1 << (max(p,default=1)-1).bit_length()

def divisors(n):
    return {i for i in range(1,n+1) if n%i == 0}

def orbit(a,r,k):
    x = a
    v = set()
    while x not in v:
        v.add(x)
        x = x*k % r
    return v

# Index roots by (multiplicative order, least exponent in orbit).
# O: Frobenius and inverse. U: inverse-square.
Otypes, toO = [], {}
orders = set.union(*(divisors(2**d+s) for d in range(1,6) for s in (-1,1)))
for r in sorted(orders-{1}):
    seen = set()
    for a in range(1,r):
        if gcd(a,r)>1 or a in seen:
            continue
        v = orbit(a,r,2)
        unitary = (-a)%r in v
        v |= {-z%r for z in v}
        seen |= v
        d = len(v)//2
        if d <= 5:
            key = (r,a)
            Otypes.append((key,d,unitary))
            for z in v:
                toO[r,z] = (key,d)

Htypes = []
for r in sorted(set.union(*(divisors(abs((-2)**i-1)) for i in range(1,6)))):
    seen = set()
    for a in range(r):
        if gcd(a,r)>1 or a in seen:
            continue
        v = orbit(a,r,-2)
        seen |= v
        if len(v)<=5:
            Htypes.append(((r,a),len(v),bool(len(v)%2)))

def choices(types, budget, i=0):
    if i == len(types):
        yield (),budget
        return
    k,d,u = types[i]
    for m in range(1+budget//d):
        for p in partitions(m):
            prefix = ((k,d,u,p),) if m else ()
            for rest,b in choices(types,budget-d*m,i+1):
                yield prefix+rest,b

# Restriction of scalars on every U_5 class: each Jordan block at
# eigenvalue z contributes a block at both z and z^2.
Hmass = defaultdict(F)
nh = 0
for factors,left in choices(Htypes,5):
    if left:
        continue
    local = ()
    primary = defaultdict(list)
    cen = 1
    for (r,a),e,u,p in factors:
        cen *= local_c(p,2**e,u)
        if r==1:
            local = tuple(sorted(p+p))
        else:
            k,d = toO[r,a]
            assert e%d==0
            primary[k].extend(p*(e//d))
    dim = sum(local)
    b = dim*(-1)**(dim//2)
    tags = [tag for pp,tag,_ in U[b] if pp==local and tag in hit_tags]
    assert len(tags)==1, (b,local,tags)
    signature = tuple(sorted((k,tuple(sorted(p))) for k,p in primary.items()))
    Hmass[b,tags[0],signature] += F(1,cen)
    nh += 1
assert sum(Hmass.values())==1
H = local_c((1,)*5,2,True)
print("|G|, |H|, degree, H-class count:",G,H,G//H,nh)

ambient = {}
for factors,left in choices(Otypes,5):
    sign = -1
    cen, oddorder, two = 1,1,1
    fpf_other = True
    sig = []
    for k,d,u,p in factors:
        sig.append((k,p))
        if u:
            sign *= (-1)**sum(p)
        cen *= local_c(p,2**d,u)
        oddorder = lcm(oddorder,k[0])
        two = max(two,order2part(p))
        scalar3 = (2**d - (-1 if u else 1))%3==0
        fpf_other &= scalar3 or all(v%2==0 for v in Counter(p).values())
    if left==0 and sign<0:
        continue
    b = 2*left*sign
    for pp,tag,c in U[b]:
        key = b,tag,tuple(sorted(sig))
        cO = c*cen
        assert (2*G)%cO==0
        mark = F(cO,2)*Hmass.get(key,0)
        assert mark.denominator==1
        check_hit = fpf_other and (not b or sign==(-1)**left) and tag in hit_tags
        assert bool(mark)==check_hit,(key,mark,check_hit)
        ambient[key] = (oddorder*max(two,order2part(pp)), cO, 2*G//cO, int(mark))
assert Hmass.keys()<=ambient.keys()
assert sum(x[2] for x in ambient.values())==G
assert sum(x[2]*x[3] for x in ambient.values())==G
assert ambient[-10,'0',()][3]==G//H

miss = {k:v for k,v in ambient.items() if not v[3]}
forced = {}
for prime in (7,17):
    count = sum(size for order,c,size,f in ambient.values() if order%prime==0)
    assert all(not f for order,c,size,f in ambient.values() if order%prime==0)
    forced[prime] = count
    print("forced",prime,"count",count,"proportion",F(count,G))
print("forced combined",sum(forced.values()),F(sum(forced.values()),G))

groups = defaultdict(list)
for (b,tag,sig),(order,c,size,_) in miss.items():
    if gcd(order,7*17)==1:
        groups[b,sig].append((tag,order,c))
print("ADDITIONAL MISSED O-CLASSES: (signed fixed-primary dimension, nonidentity primary factors): [(quadratic tag, order, |C_O|)]")
for key,rows in sorted(groups.items()):
    print(key,rows)
D = sum(v[2] for v in miss.values())
print("O-bundles in G, hit, forced missed, additional missed:",
      len(ambient),len(ambient)-len(miss),len(miss)-sum(map(len,groups.values())),sum(map(len,groups.values())))
print("additional mass:",D-sum(forced.values()),F(D-sum(forced.values()),G))
print("D, delta, 325D, 89|G|, difference:",D,F(D,G),325*D,89*G,325*D-89*G)
```
