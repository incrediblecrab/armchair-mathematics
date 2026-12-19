```python
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd

def mul(a,b):
    v = 0
    while b:
        j = b & -b
        v ^= a << (j.bit_length()-1)
        b ^= j
    return v

def rev(a,d):
    return int(f"{a:0{d+1}b}"[::-1],2)

def reconstructed(k):
    n = 2*k+1
    a,b = 7,27
    c,e = rev(b,4),rev(a,4)
    t0 = (1 << (n-10))-1
    t1 = rev(mul(t0,5),n-8)
    def cols(u,v):
        return tuple(mul(t,mul(h,h)) for h in (u,v) for t in (t0,t1))
    A,B = cols(a,b),cols(c,e)
    assert all(v[0]|v[1]|v[2]|v[3] == (2 << n)-1 for v in (A,B))
    orbit = set()
    for swap,rx,rz in product(range(2),repeat=3):
        def act(v):
            return tuple(rev(h,n) if rz else h for h in (v[::-1] if rx else v))
        orbit.add((act(B),act(A)) if swap else (act(A),act(B)))
    return A,B,orbit

def ranks(k,A,B):
    q = 6*k+5
    def outer(cols,y):
        return [(y*(-5+3*i),y,y*(-3*k-2+3*j)) for i,h in enumerate(cols)
                for j in range(2*k+2) if h>>j&1]
    out = outer(A,-1)+outer(B,1)+[(-1,2,-1)]
    mid = [(x,z) for x in range(-11,12,2) if x!=1
                 for z in range(-q,q+1,2) if z!=1]
    n = len(mid)
    def direction(dx,dy,dz):
        g = gcd(gcd(dx,dy),dz)*(1 if dy>0 else -1)
        return dx//g,dy//g,dz//g
    hits = defaultdict(int)
    for i,(x,z) in enumerate(mid):
        bit = 1<<i
        for a,y,b in out:
            hits[direction(a-x,y,b-z)] |= bit
    groups = defaultdict(lambda: defaultdict(set))
    for (i,(a,y,b)),(j,(c,h,e)) in combinations(enumerate(out),2):
        if h == y:
            continue
        d = direction(c-a,h-y,e-b)
        s,t,w = d
        groups[d][t*a-y*s,t*b-y*w].update((i,j))
    # Lowest bit is the affine RHS; remaining bits are middle occupancies.
    rows = {}
    for d in hits.keys() | groups.keys():
        loss = sum(len(v)-1 for v in groups.get(d,{}).values())
        rows[d] = hits.get(d,0)*2 + (loss&1)
    def reduce_row(v):
        while v and (p:=v.bit_length()-1) in piv:
            v ^= piv[p]
        return v
    def add(v):
        v = reduce_row(v)
        if v:
            piv[v.bit_length()-1] = v
    def snapshot():
        return (len(piv),*(sum(bool(reduce_row(2<<i)) for i,(a,b) in enumerate(mid)
                               if a==x) for x in (-11,11)))
    piv = {}
    for (s,t,w),v in rows.items():
        if s < -6*t or s > 5*t:
            add(v)
    for (s,t,w),v in rows.items():
        if s in (-6*t,5*t):
            add(v)
    first = snapshot()
    for (s,t,w),v in rows.items():
        if s in (-3*t,2*t):
            add(v)
    second = snapshot()
    assert 0 not in piv
    for v in rows.values():
        add(v)
    add(2*((1<<n)-1)+(len(out)&1))
    return first,second,(len(piv)-(0 in piv),len(piv))

for k in (10,11):
    A,B,orbit = reconstructed(k)
    if k==10:
        assert A==(0x67f3,0x3f07e,0x618c3,0x3cf79e)
    print("k",k,"seed",tuple(map(hex,A)),tuple(map(hex,B)),"orbit size",len(orbit))
    counts = Counter(ranks(k,C,D) for C,D in orbit)
    print("((rank,live left,right) after two/four apex columns, all-line ranks):",
          sorted(counts.items()))
```
