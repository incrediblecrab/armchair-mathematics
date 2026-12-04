```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import gcd

def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def orient(x): return max(x,tuple(-a for a in x))
def cross(x,y):
    a,b,c=x; d,e,f=y
    return (b*f-c*e,c*d-a*f,a*e-b*d)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def mask(xs): return sum(1<<x for x in set(xs))

def hard_case(n,a,b):
    D={0,1,2,a,a+1,b,b+1}
    B=sorted(set(range(n))-D)
    targets={mask((x+t)%n for x in B) for t in range(n)}
    full=(1<<n)-1
    # Four words. Each nonzero difference has zeros in just one
    # consecutive three-point block, hence cannot have B in its zeros.
    u,v=0b000111111,0b111000111
    code=(0,u,v,u^v)
    assert n==9 and all(not any(t & d == 0 for t in targets) for d in code[1:])
    cosets={tuple(sorted(x^c for c in code)) for x in range(1<<n)}
    bad_pairs=[(x,y) for C in cosets for x,y in combinations(C,2)
               if any(t & ~(x&y)==0 for t in targets)]
    B0=mask(B)
    star=[x for x in range(1<<n) if x&B0==B0]
    assert not bad_pairs and len(star)==len(cosets)==128
    assert all(any(t & ~(x&y)==0 for t in targets)
               for x,y in combinations_with_replacement(star,2))
    print("HARD",n,a,b,"B",B,"code",code,"cosets",len(cosets),
          "distinct_within_coset_pairs",6*len(cosets),"compatible",len(bad_pairs),
          "canonical_lower",len(star),flush=True)

for a,b in [(4,7),(7,4),(3,6),(6,3)]:
    hard_case(9,a,b)

def finite_reduction(h):
    P=([(i,0,0) for i in range(5)]+[(0,1,0)] if h==6 else
       [(i,0,0) for i in range(3)]+[(i,1,0) for i in range(2)]
                                   +[(i,0,1) for i in range(2)])
    triples={add(add(x,y),z) for x,y,z in combinations_with_replacement(P,3)}
    E=sorted({orient(sub(x,y)) for x,y in combinations(triples,2)})
    bits={e:1<<i for i,e in enumerate(E)}
    forbidden=0
    for x,y in combinations(P,2): forbidden|=bits[orient(sub(x,y))]
    normals={orient(cross(x,y)) for x,y in combinations(E,2)}
    M=max(max(abs(t) for e in E for t in e),
          max(abs(t) for v in normals for t in v),
          max(abs(dot(e,v)) for e in E for v in normals))
    F=max(abs(v[0]) for v in normals)

    # Above M the relation rows have rank <=2, and their rational span
    # does not contain (1,0,0), by the nonzero-minor divisibility bound.
    # In rank two choose independent rows x,y; f=x_q*y_r-x_r*y_q != 0.
    # Keeping x.(1,a,b)=m*n and y.(1,a,b)=l*n, replace n with n' in
    # [M+1,M+|f|] congruent to n modulo |f|. Cramer's rule still gives
    # integral a',b'. Every row in the span retains its relation status
    # since e.(1,a',b')/n'=e.(1,a,b)/n. No outside row can vanish
    # since that would give a nonzero determinant divisible by n'>M.
    # Thus rank two is exhausted by enumerating n <= M+F.

    # In rank one, the multiples k*w that vanish are exactly those with
    # k divisible by the order of w.(1,a,b) in the cyclic group.
    low={0}
    rays=defaultdict(list)
    for e in E:
        if e[1:]!=(0,0):
            rays[tuple(v//gcd(*e) for v in e)].append(e)
    for ray in rays.values():
        for order in range(1,1+max(gcd(*e) for e in ray)):
            t=sum(bits[e] for e in ray if gcd(*e)%order==0)
            if not t&forbidden: low.add(t)

    N=max(60,M+F)
    projection=defaultdict(list)
    for (p,q,r),u in bits.items(): projection[q,r].append((p,u))
    reps={}
    for n in range(h+1,N+1):
        lookup=[]
        for (q,r),items in projection.items():
            tab=[0]*n
            for p,u in items: tab[-p%n] |= u
            lookup.append((q,r,tab))
        for a in range(5 if h==6 else 3,n if h==6 else n-1):
            for b in ([0] if h==6 else range(3,n-1)):
                if h==7 and abs(a-b)<2: continue
                t=0
                for q,r,tab in lookup: t|=tab[(q*a+r*b)%n]
                assert not t&forbidden
                reps.setdefault(t,(n,a,b))
    assert low<=reps.keys(), "rank <=1 coverage incomplete"

    def orbit(t):
        rows=[e for i,e in enumerate(E) if t>>i&1]
        images=set()
        for swap in range(1+(h==7)):
            for reflect in range(2):
                typ=0
                for x,y,z in rows:
                    if swap: y,z=z,y
                    if reflect: x,y,z=x+(4*y if h==6 else y+z),-y,-z
                    typ|=bits[orient((x,y,z))]
                images.add(typ)
        return images
    remaining=set(reps)
    sizes=Counter()
    while remaining:
        o=orbit(next(iter(remaining)))
        assert o<=remaining
        remaining-=o
        sizes[len(o)]+=1
    if h==7:
        hard=59956831656109849791829380791919769760015804287435008
        hard_reps=sorted(reps[t] for t in orbit(hard))
        assert hard_reps==[(9,3,6),(9,4,7),(9,6,3),(9,7,4)]
    print("EXHAUSTIVE",h,"M",M,"F",F,"scanned_through",N,
          "rank_0_or_1_types_all_realized",len(low),
          "all_realizable_types",len(reps),"all_have_reps_by_n",max(v[0] for v in reps.values()),
          "realizable_orbits",sum(sizes.values()),"orbit_size_histogram",dict(sizes),
          flush=True)

for h in (6,7):
    finite_reduction(h)
```
