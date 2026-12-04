```python
from collections import Counter
from fractions import Fraction as F

# Uniform tail certificate; the empty hole is budgeted separately.
h = 12
E = F(5*(2*h+7), 1 << (h+1))
# N(l) counts positive-overlap shifts losing <=l sites of D.
# If l<k, the longest source run meets one target run in >=k+2-l sites.
# The target is no longer than the source, so its start offset has |u|<=l:
# N(l)<=3(2l+1). If l>=k, N(l)<=|D-D|<=5(2k+3). Thus always
# N(l)<=5(2l+3). Summation against 2^(-l-1), from l=h+1 upwards,
# bounds the expected omitted-witness count of a nonempty subhole by E
# (using a uniform subhole and counting the empty one's contribution as 0).

def bits(p):
    while p:
        b = p & -p
        yield b.bit_length()-1
        p ^= b

def model(k, delta):
    L = (k+2,k+1,k)
    d = sum(L)
    V = 1<<d
    starts = (0,L[0],L[0]+L[1])
    R, cover = [], []
    for a in ((0,) if delta is None else (-1,0,1)):
        for e in range(-h-2,h+3):
            c = 0
            for i,l in enumerate(L):
                j = (i-a)%3
                u = e + ((j+a-i)//3)*(delta or 0)
                for x in range(max(0,u),min(l,u+L[j])):
                    c |= 1<<(starts[i]+x)
            if d-c.bit_count()<=h:
                R.append((a,e))
                cover.append(c)
    r = len(R)
    idx = {t:i for i,t in enumerate(R)}
    wt = Counter({(1<<r)-1:1})
    for x in range(d):
        p = sum(1<<i for i,c in enumerate(cover) if c>>x&1)
        z = wt.copy()
        for q,w in wt.items():
            z[q&p] += w
        wt = z
    assert sum(wt.values())==V and all(q & (1<<idx[0,0]) for q in wt)

    # Count retained masks with >=j witnesses. For a good anchor with
    # j true witnesses, its entire mask occurs here in a containing
    # block. For each of its j blocks count only holes not already
    # seen in an earlier block; impose only *forced* shift equalities.
    rows = {j:[(q,w) for q,w in wt.items() if q.bit_count()>=j]
            for j in range(3,r+1)}
    A = {j:F(sum(w for q,w in row),V) for j,row in rows.items()}
    forced = {}
    for i,(a,e) in enumerate(R):
        for v,(b,f) in enumerate(R):
            z = (b-a+1)//3
            diff = (b-a-3*z, f-e+z*(delta or 0))
            forced[i,v] = (1<<idx[diff]) if diff in idx else 0
    cache, U = {}, {}
    for p in wt:
        j = p.bit_count()
        if j<3:
            continue
        prev, count = [], 0
        for i in bits(p):
            f = 0
            for v in prev:
                f |= forced[i,v]
            if (j,f) not in cache:
                cache[j,f] = sum(w for q,w in rows[j] if not q&f)
            count += cache[j,f]
            prev.append(i)
        U[j] = max(U.get(j,F(0)),F(count,V))
    return R,cover,A,U

def check_actual(k,n,s,R,covers):
    D = [a+i for a,l in zip((0,s,2*s),(k+2,k+1,k)) for i in range(l)]
    Dset = set(D)
    actual = {}
    for t in range(n):
        c = sum(1<<i for i,x in enumerate(D) if (x-t)%n in Dset)
        if len(D)-c.bit_count()<=h:
            actual[t] = c
    modeled = {(a*s+e)%n:c for (a,e),c in zip(R,covers)}
    assert len(modeled)==len(R) and modeled==actual

thresholds = range(4,11)
worst_high = {M:(F(0),None) for M in thresholds}
worst_small, worst_long = (F(0),None), (F(0),None)
checks = 0
for k in range(13,26):
    for delta in [None]+list(range(-2*(h+2),2*(h+2)+1)):
        R,cover,A,U = model(k,delta)
        r = len(R)
        # Compare actual shifts and every covered coordinate at the two
        # tightest realizable spacings for each of the model geometries.
        for dd in ([delta] if delta is not None else [-51,-29,29,53]):
            s0 = max(2*k+4,dd+2*k+2)
            for s in (s0,s0+1):
                check_actual(k,3*s-dd,s,R,cover)
                checks += 1
        # m = minimum true witness count of a nonempty family member.
        # For m>r charge m-r omissions in each containing anchor block.
        long = (r+1)*E
        if long>worst_long[0]:
            worst_long = long,(k,delta,r)
        # For M<=m<=r use only the m blocks of a minimum anchor.
        for M in thresholds:
            for m in range(M,r+1):
                high = m*(A[m]+E)
                if high>worst_high[M][0]:
                    worst_high[M] = high,(k,delta,m)
        # Good holes have their entire true mask retained in some
        # containing block. Choose the good hole with fewest witnesses j.
        # All good holes have >=j true witnesses. Those counted in a block
        # with <j retained witnesses cost <=E per block. If no good holes
        # exist this part contributes zero. Bad holes cost <=mE separately.
        for j,u in U.items():
            small = u+j*E
            if small>worst_small[0]:
                worst_small = small,(k,delta,j,u)
print("model_count",13*58,"actual_geometry_checks",checks,"E",E)
print("max_j(U_j+jE)",worst_small,"max_(r+1)E",worst_long)
for M in thresholds:
    low = (M-1)*E + worst_small[0]
    v = max(low,worst_high[M][0],worst_long[0])
    print("M",M,"m<M",low,"M<=m<=r",worst_high[M],"all_nonempty",v,
          "including_empty_below_star",v+F(1,1<<42)<1)
print("finite_tables_k1_to_12",sum((198,399,668,1005,1410,1883,2424,
                                      3033,3710,4455,5268,6149)))
```
