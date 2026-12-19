```python
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import sympy as sp

# Complete finite family: symmetric orbital schemes of V ⋊ H on
# V = (F_q,+), H <= GammaL(1,q), q <= 8192, ranks 6 through 12.
# Enumerate labeled relation partitions, not just selected subgroups.
BOUND = 8192
stats = defaultdict(Counter)
ranks = defaultdict(Counter)
survivors = defaultdict(Counter)
examples = {}
near = {}
seed_counts = Counter()

def field(p, m):
    q = p**m
    v = np.arange(q, dtype=np.int64)
    places = [p**j for j in range(m)]
    if m == 1:
        low = None
        a = int(sp.primitive_root(p))
        nxt = (v*a) % p
    else:
        # First primitive monic polynomial x^m + low, low in base p.
        top = v // places[-1]
        shift = (p*v) % q
        for low in range(1,q):
            if low % p == 0:
                continue
            if p == 2:
                nxt = shift ^ (top*low)
            else:
                nxt = sum(j*((shift//j-top*(low//j)) % p) for j in places)
            z, length = int(nxt[1]), 1
            while z != 1:
                z, length = int(nxt[z]), length+1
            if length == q-1:
                break
        else:
            raise AssertionError(("no primitive polynomial",p,m))
    powers = np.empty(q-1, dtype=np.int64)
    z = 1
    for j in range(q-1):
        powers[j], z = z, int(nxt[z])
    assert z == 1 and len(np.unique(powers)) == q-1
    def subtract(y):
        if p == 2: return v ^ y
        if m == 1: return (v-y) % p
        return sum(j*((v//j-y//j) % p) for j in places)
    return low, powers, subtract

def partitions(p,m):
    q = p**m
    div = list(map(int,sp.divisors(q-1)))
    seen = set()
    for s in map(int,sp.divisors(m)):
        u = m//s
        a = p**s
        norm = (q-1)//(a-1)
        for e in div:
            # H ∩ F_q^* = <alpha^e>. The u Frobenius cosets of
            # this subgroup can fuse at most u exponent classes each.
            if not 5 <= e <= 11*u: continue
            for h in range(e):
                # A lift of Frobenius^s is x -> alpha^h x^(p^s).
                # Its u-th power must lie in <alpha^e>.
                if (norm*h) % e: continue
                tab = [0]*e
                n = 0
                for t in range(e):
                    if tab[t]: continue
                    n += 1
                    j = t
                    while not tab[j]:
                        tab[j] = n
                        j = (a*j+h) % e
                    assert j == t
                if not 5 <= n <= 11: continue
                neg = 0 if p == 2 else ((q-1)//2) % e
                if any(tab[t] != tab[(t+neg)%e] for t in range(e)): continue
                seed_counts["symmetric group presentations"] += 1
                w = next(w for w in div if e%w == 0 and
                         all(tab[t] == tab[t%w] for t in range(e)))
                key = tuple(tab[:w])
                if key in seen: continue
                seen.add(key)
                yield ("cyclotomic" if n == w else "proper semilinear fusion",
                       e,s,h,key)

def tensor_from_field(powers,subtract,tab):
    q = len(powers)+1
    r = max(tab)+1
    col = np.zeros(q, dtype=np.int64)
    col[powers] = np.asarray(tab)[np.arange(q-1)%len(tab)]
    reps = [0]+[int(powers[tab.index(j)]) for j in range(1,r)]
    P = np.empty((r,r,r),dtype=np.int64)
    for h,y in enumerate(reps):
        P[:,h,:] = np.bincount(r*col[subtract(y)] + col,
                               minlength=r*r).reshape(r,r)
    val = np.bincount(col)
    assert np.array_equal(P[0],np.eye(r,dtype=int))
    assert np.array_equal(P[:,0,:],np.diag(val))
    assert np.all(P.sum(axis=0)==val[None,:]) and np.all(P.sum(axis=2)==val[:,None])
    W = P*val[None,:,None]
    assert np.array_equal(W,W.transpose(0,2,1))
    return P

x = sp.Symbol("x")
X = sp.Poly(x,x,domain=sp.QQ)
O = X**0

@lru_cache(None)
def compare(b,c):
    d,k = len(b),b[0]
    a = [k-B-C for B,C in zip(b+(0,),(0,)+c)]
    f,g = O,X-a[0]
    for j in range(1,d+1):
        f,g = g,(X-a[j])*g-b[j-1]*c[j-1]*f
    f = g.exquo(X-k)
    roots = f.intervals(eps=sp.Rational(1,2**24))
    assert len(roots)==d and all(m==1 for iv,m in roots)
    l,h = roots[-1][0]
    z = sp.ceiling(l)
    if z<=h and f.eval(z)==0: l=h=z
    S = [0*O,O]
    for j in range(1,d):
        v = k*O+(X-k)*S[j]+c[j-1]*(S[j]-S[j-1])
        S.append(S[j]+v.mul_ground(sp.Rational(1,b[j])))
    assert (k*O+(X-k)*S[d]+c[-1]*(S[d]-S[d-1])).monic()==f
    def sign(v):
        if l==h: return int(sp.sign(v.eval(l)))
        if v.is_zero: return 0
        common=f.gcd(v)
        if common.degree()>0 and common.count_roots(l,h): return 0
        u,w=l,h
        while True:
            lo=hi=0
            for a in v.all_coeffs():
                vals=(lo*u,lo*w,hi*u,hi*w)
                lo,hi=min(vals)+a,max(vals)+a
            if lo>0: return 1
            if hi<0: return -1
            u,w=f.refine_root(u,w,steps=6)
    def test(i,e): return sign(i*i*S[e]-e*e*S[i])
    return f,(l,h),S,test(d-1,d),[
        (i,test(i,d-1),test(i,d),test(i,i+2)) for i in range(d//2+1,d-1)]

def bits(z):
    while z:
        a=z&-z
        yield a.bit_length()-1
        z ^= a

def layers(rows):
    parts,seen,front = [1],1,1
    while front:
        nxt=0
        for j in bits(front): nxt |= rows[j]
        front=nxt & ~seen
        if front:
            parts.append(front)
            seen |= front
    return parts,seen

def scan(group,name,P):
    C=stats[group]
    r=len(P)
    ranks[group][r]+=1
    C["scheme_partitions"]+=1
    C["unions"]+=(1<<(r-1))-1
    sup=[tuple(sum(1<<int(j) for j in np.flatnonzero(row)) for row in M) for M in P]
    full=(1<<r)-1
    active=[]
    for j in range(1,r):
        parts,seen=layers(sup[j])
        if seen!=full or len(parts)>5:
            active.append(j)
    # A union containing a connected diameter-at-most-four singleton
    # spans the same vertices and cannot increase any distance.
    C["certified_small_by_spanning_subgraph"]+=(1<<(r-1))-(1<<len(active))
    unions=[(0,)*r]
    for mask in range(1,1<<len(active)):
        bit=mask&-mask
        rows=tuple(a|b for a,b in zip(unions[mask^bit],sup[active[bit.bit_length()-1]]))
        unions.append(rows)
        parts,seen=layers(rows)
        d=len(parts)-1
        if d<5: continue
        C["D>=5"]+=1
        rel=tuple(active[t] for t in bits(mask))
        assert parts[1]==sum(1<<j for j in rel)
        J=[list(bits(t)) for t in parts]
        M=P[list(rel)].sum(axis=0)
        Q=np.column_stack([M[:,j].sum(axis=1) for j in J])
        if any(np.any(Q[j]!=Q[j[0]]) for j in J): continue
        L=Q[[j[0] for j in J]]
        b,c=tuple(map(int,L.diagonal(1))),tuple(map(int,L.diagonal(-1)))
        C["DR"]+=1
        C["disconnected_DR"]+=int(seen!=full)
        C["multi_DR"]+=int(len(rel)>1)
        survivors[group][b,c]+=1
        f,(l,h),S,end,tests=compare(b,c)
        C[("larger_D","endpoint_tie","larger_D-1")[end+1]]+=1
        if len(rel)>1 and (group,b,c) not in examples:
            examples[group,b,c]=(name,rel,(l,h),
                tuple(i*i/S[i].eval(l) for i in range(d//2+1,d+1)) if l==h else None)
        for i,p,q,step in tests:
            C["interior_tests"]+=1
            C["strict_loss_to_both"]+=int(max(p,q)<0)
            C["two_step_drops"]+=int(step>0)
            gaps=[i*i*S[e]-e*e*S[i] for e in (d-1,d)]
            if min(p,q)>0:
                C["counterexample"]+=1
                print("COUNTEREXAMPLE:",name,"relation IDs",rel,"b,c",b,c,
                      "theta1",f.as_expr(),(l,h),"interior",i,"positive gaps",
                      [v.eval(l) if l==h else v.as_expr() for v in gaps],flush=True)
            if l==h and len(rel)>1:
                ratio=min(i*i*S[e].eval(l)/(e*e*S[i].eval(l)) for e in (d-1,d))
                if group not in near or ratio>near[group][0]:
                    near[group]=(ratio,name,rel,b,c,l,i,tuple(v.eval(l) for v in gaps))

fields=Counter()
for p in sp.primerange(2,BOUND+1):
    p=int(p)
    q,m=p,1
    while q<=BOUND:
        pres=list(partitions(p,m))
        if pres:
            fields["with schemes"]+=1
            fields["proper extension fields with schemes"]+=int(m>1)
            low,powers,subtract=field(p,m)
            for group,e,s,h,tab in pres:
                P=tensor_from_field(powers,subtract,tab)
                scan(group,(p,m,low,e,s,h,tab),P)
        q,m=q*p,m+1

print("Field bound",BOUND,dict(fields),dict(seed_counts))
for g,C in stats.items():
    print(g,dict(C),"ranks",dict(sorted(ranks[g].items())),
          "distinct DR arrays",len(survivors[g]))
print("Combined",dict(sum(stats.values(),Counter())),"distinct DR arrays",compare.cache_info().currsize)
for g,counts in survivors.items():
    print("Non-polygon survivor arrays",g,[(arr,n) for arr,n in counts.items() if arr[0][0]>2])
print("Distinct multi-relation survivor arrays by group:",len(examples))
for a,v in list(examples.items())[:10]: print("Multi-relation example",a,v)
for g,rec in near.items(): print("Best multi-relation rational-theta interior ratio",g,rec)
```
