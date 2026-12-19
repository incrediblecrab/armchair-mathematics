```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm

# Norm-eight Leech vectors are in 1/sqrt(8) coordinates, so sum x_i^2=64.
# For the reference vector f=8e_23, its stabilizer in each parent
# fixes the distinguished coordinate frame. The dot-product filters below
# are invariant under the parent. Checking their cardinalities against
# the indices proves they are the single required orbits.
C = [0]
poly = sum(1 << i for i in [0,1,5,6,7,9,11])
for j in range(12):
    C += [w ^ (poly << j) for w in C]
C = tuple(w | ((w.bit_count() & 1) << 23) for w in C)
assert len(set(C)) == 4096

def perm(rows):
    a = list(range(24))
    for r in rows:
        for i,j in zip(r,r[1:]+r[:1]):
            a[i] = j
    return tuple(a)

I = tuple(range(24))
def power(a,k):
    b = I
    for _ in range(k):
        b = tuple(a[i] for i in b)
    return b

def cycles(a):
    rows = []
    rem = set(I)
    while rem:
        i = min(rem)
        r = []
        while i in rem:
            r.append(i)
            rem.remove(i)
            i = a[i]
        rows.append(r)
    return rows

# Group rational-power mates only when they generate the same cyclic
# subgroup. Masses are the verified ordinary class sizes from run 1.
a7 = perm([[1,14,16,2,22,19,3],[4,13,20,11,6,21,9],[5,12,15,10,18,8,17]])
a4 = perm([[1,2,20,14],[3,7,11,15],[4,12],[5,18],[6,17,8,19],[10,13,22,21]])
a5 = perm([[1,15,22,4,14],[2,3,20,18,16],[5,6,12,8,21],[7,19,17,11,10]])
a6 = perm([[1,7,8,11,9,22],[2,5,17],[3,14,21,16,15,19],[4,10],[6,12,20],[13,18]])
a11 = perm([[1,17,5,4,18,15,12,3,7,16,10],[2,11,22,19,9,21,20,14,8,6]])
a8 = perm([[1,10,16,15],[2,5],[3,20,8,22,4,17,7,13],[6,21,19,14,12,18,9,11]])
M22 = [(I,1),(a7,126720),(a4,27720),(power(a4,2),1155),(a5,88704),
       (a6,36960),(power(a6,2),12320),(a11,80640),(a8,55440),
       (power(a8,2),13860)]

b11 = perm([[0,15,9,13,4,14,8,22,17,20,12],[1,19,16,5,18,6,7,10,21,11,2]])
b8 = perm([[0,10,12,15,11,21,19,20],[1,14,18,8,9,3,22,17],[2,5,16,6],[4,13]])
b14 = perm([[0,17],[1,7,3,8,14,21,2,20,10,4,5,22,12,15],[6,13,11,19,18,9,16]])
b23 = perm([[0,6,5,12,4,9,22,21,14,20,1,18,2,3,16,11,7,19,10,8,13,17,15]])
b15 = perm([[0,18,21,5,20],[1,11,6,7,14,4,10,22,8,3,13,19,9,2,12],[15,16,17]])
b6 = perm([[0,1,19,6,10,16],[2,17],[4,13,22,7,15,9],[5,20,18],[8,11],[12,21,14]])
M23 = [(I,1),(b11,1854720),(b8,1275120),(power(b8,2),318780),
       (power(b8,4),3795),(power(b15,3),680064),(b14,1457280),
       (power(b14,2),1457280),(b23,887040),(b15,1360128),
       (power(b15,5),56672),(b6,850080)]

@lru_cache(None)
def options(n,r):
    return tuple(x for x in range(-8,9) if x%4 == r and n*x*x <= 64)

@lru_cache(None)
def distribution(types):
    if not types:
        return {(0,0):1}
    n,r = types[-1]
    result = Counter()
    for (q,s),k in distribution(types[:-1]).items():
        for x in options(n,r):
            if q+n*x*x <= 64:
                result[q+n*x*x,s+n*x] += k
    return result

def fixed(a, pair):
    rows = cycles(a)
    special = [23,0] if pair else [23]
    assert all(a[i]==i for i in special)
    other = [(len(r),sum(1<<i for i in r)) for r in rows if r[0] not in special]
    signatures = Counter()
    for w in C:
        if any(w & u not in (0,u) for _,u in other):
            continue
        for m in (0,1):
            t = tuple(sorted((n,m+2*int(bool(w&u))) for n,u in other))
            sp = tuple(m+2*((w>>i)&1) for i in special)
            signatures[m,t,sp] += 1
    ans = Counter()
    for (m,t,sp),mult in signatures.items():
        d = distribution(t)
        for x in options(1,sp[0]):
            for y in (options(1,sp[1]) if pair else (0,)):
                q = 64-x*x-y*y
                # w_i=(1,...,5,...,1), v_i=(1,...,-3,...,1).
                # HS: (w_23,f)=5 and (w_0,f)=1.
                # McL: (w_23,f)=5 and (v_0,f)=1.
                # Co3: (w_23,f)=5. Co2: (v_23,f)=3, with f=-8e_23
                # as the reference instead of +8e_23.
                conditions = ([("HS",40-4*x,8-4*y),("McL",40-4*x,8+4*y)]
                              if pair else
                              [("Co3",40-4*x,40-4*x),("Co2",24+4*x,24+4*x)])
                for name,s,s2 in conditions:
                    if s==s2 and s%8==4*m:
                        ans[name] += mult*d.get((q,s-x-y),0)
    return ans

for H,N,pair,degrees in [(M22,443520,True,{"HS":100,"McL":2025}),
                          (M23,10200960,False,{"Co2":4147200,"Co3":48600})]:
    assert sum(k for a,k in H)==N
    hit = {g:Counter() for g in degrees}
    for a,k in H:
        o = lcm(*(len(r) for r in cycles(a)))
        b = fixed(a,pair)
        print("order",o,"H mass",k,"fixed",dict(b),flush=True)
        if a==I:
            assert dict(b)==degrees
        for g,n in degrees.items():
            assert b[g]>0
            hit[g][o] += Fraction(k*n,b[g])
    for g,n in degrees.items():
        assert all(v.denominator==1 for v in hit[g].values())
        G = N*n
        D = G-sum(hit[g].values())
        print(g,"hit counts by order",sorted((o,int(v)) for o,v in hit[g].items()),
              "D",int(D),"delta",D/G,"margin",325*D-89*G,flush=True)
```
