```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

# Complete the missing HS rows of indices 1100 (S8), 4125 and 5600.
N, n = 44352000, 100
I = np.arange(n, dtype=np.uint8)
S = [np.frombuffer(bytes.fromhex(s),np.uint8) for s in (
    "12255528003e4a27323b31473929244563573a2646565a505f0b075d091e2301114e1a2e4f6051142b1b61525e2f064c050d62045c5853151d592a035b2d5449360c2c42374402300e1c480a223c3d1334081819401043413f331f3821350f4b20164d17",
    "0649501d2044245940263153633741294f383400173c2b33183e2a36393d351b6225322c3054582d484215121016040211030e4c5d2f5e4e2e1a4a5a0b05011f431e3f52512760280d0814562346075c4b5b4d211c4522550f0c0a3b3a5f095719471361")]
G = PermutationGroup([Permutation(s.tolist()) for s in S])
assert G.order()==N
K = G.stabilizer(0)
neighborhood = next(o for o in K.orbits() if len(o)==22)
A = np.zeros((n,n),np.uint8)
transport = {0:I}
queue = [0]
for a in queue:
    z = transport[a]
    A[a,z[list(neighborhood)]] = 1
    for s in S:
        b = int(s[a])
        if b not in transport:
            queue.append(b)
            transport[b] = s[z]
assert np.array_equal(A,A.T) and np.all(A.sum(axis=1)==22)

def chain(preferred=()):
    bs,sg = G.schreier_sims_incremental(base=list(preferred))
    ss = [np.array(s.array_form,np.uint8) for s in sg]
    stages = []
    for b in bs:
        ts,seen = [I],{b}
        for u in ts:
            for s in ss:
                a = int(s[u[b]])
                if a not in seen:
                    seen.add(a)
                    ts.append(s[u])
        stages.append((b,np.stack(ts)))
        ss = [s for s in ss if s[b]==b]
    assert prod(len(ts) for _,ts in stages)==N
    return stages

def powers(g):
    ps,z = [I],g
    while not np.array_equal(z,I):
        ps.append(z)
        z = g[z]
    return np.stack(ps)

def cycles(g):
    seen,cs = set(),[]
    for b in range(n):
        if b not in seen:
            C = []
            while b not in seen:
                C.append(b)
                seen.add(b)
                b = int(g[b])
            cs.append(C)
    return sorted(cs,key=lambda C:-len(C))

def coarse(ps):
    d = len(ps)
    v = [128*int(np.count_nonzero(g==I))+int(A[I,g].sum()) for g in ps]
    return min(tuple(v[(j*k)%d] for j in range(d)) for k in range(d) if gcd(k,d)==1)

# Count the u in HS with u*g*u^-1 in the generators of <h>.
# Used both for the diagonal marks and to separate equal coarse keys.
def conjugators(g,h,stop=False):
    ps = powers(h)
    d = len(ps)
    if d==1:
        return N if np.array_equal(g,I) else 0
    cs = cycles(g)
    src = np.zeros(n,np.uint8)
    dst = np.zeros(n,np.uint8)
    for C in cs:
        src[C] = len(C)
    for C in cycles(h):
        dst[C] = len(C)
    levels = chain([v for C in cs for v in C][:8])
    total = 0
    for k in range(1,d):
        if gcd(k,d)!=1:
            continue
        target = ps[k]
        arr = I.reshape(1,n)
        assigned = {}
        for b,ts in levels:
            if not len(arr):
                break
            block = max(1,40000//len(ts))
            survivors = []
            for beg in range(0,len(arr),block):
                z = arr[beg:beg+block][:,ts].reshape(-1,n)
                ok = dst[z[:,b]] == src[b]
                if b in assigned:
                    root,s = assigned[b]
                    ok &= z[:,b] == ps[(s*k)%d,z[:,root]]
                if np.any(ok):
                    survivors.append(z[ok])
            arr = np.concatenate(survivors) if survivors else np.empty((0,n),np.uint8)
            if b not in assigned:
                v,s = b,0
                while v not in assigned:
                    assigned[v] = (b,s)
                    s += 1
                    v = int(g[v])
        if len(arr):
            total += int(np.count_nonzero(np.all(arr[:,g]==target[arr],axis=1)))
            if stop and total:
                return total
    return total

rng = np.random.default_rng(216)
P = np.tile(I,(1024,1))
stages = chain()
for _,ts in stages:
    P = np.take_along_axis(P,ts[rng.integers(len(ts),size=len(P))],axis=1)
witness, eight = {},[]
for g in P:
    ps = powers(g)
    for e in sorted({gcd(k,len(ps)) for k in range(len(ps))}):
        h = ps[e % len(ps)]
        hs = ps[(np.arange(len(ps)//e)*e)%len(ps)]
        k = coarse(hs)
        if len(hs)!=8:
            witness.setdefault(k,h.copy())
        elif len(eight)<3 and not any(k==j and conjugators(h,a,True) for j,a in eight):
            eight.append((k,h.copy()))
assert len(eight)==3
columns = []
for k,g in sorted(list(witness.items())+eight,key=lambda v:(len(v[0]),v[0])):
    d = len(k)
    normal = conjugators(g,g)
    assert normal % d == 0 and N % normal == 0
    diag = normal//d
    phi = sum(gcd(j,d)==1 for j in range(d))
    w,r = divmod(N*phi,d*diag)
    assert not r
    columns.append((g,d,diag,w))
assert len(columns)==22 and sum(t[-1] for t in columns)==N
print("HS unrestricted generator mass",sum(t[-1] for t in columns),flush=True)

# Search the two involution classes exactly; orbit lengths and divisibility
# discard generated subgroups that cannot have the requested order.
def element_orbit(g):
    q = [g.tobytes()]
    seen = set(q)
    maps = [(s,np.argsort(s)) for s in S]
    for v in q:
        a = np.frombuffer(v,np.uint8)
        for s,si in maps:
            b = s[a[si]].tobytes()
            if b not in seen:
                seen.add(b)
                q.append(b)
    return q

invol = []
for g,d,diag,w in columns:
    if d==2:
        o = element_orbit(g)
        assert len(o)==w
        invol.extend(o)
invol = [invol[int(j)] for j in rng.permutation(len(invol))]

# With a fixed prime-cycle generator, compute point orbits of <g,t>
# by saturating bit masks for the cycles of g.
def pair_orbits(g,t):
    left = set(range(n))
    orb = []
    while left:
        a = next(iter(left))
        q = [a]
        left.remove(a)
        for x in q:
            for y in (g[x],t[x]):
                if y in left:
                    left.remove(y)
                    q.append(y)
        orb.append(q)
    return orb

def subset_orbit(seed,cap):
    Q = [bytes(sorted(seed))]
    seen = set(Q)
    maps = [bytes.maketrans(bytes(I),bytes(s)) for s in S]
    for a in Q:
        for f in maps:
            b = bytes(sorted(a.translate(f)))
            if b not in seen:
                seen.add(b)
                Q.append(b)
                assert len(Q)<=cap
    return Q

found = []
for p,targets in [(7,{40320:1,10752:1}),(11,{7920:2})]:
    g = next(g for g,d,_,_ in columns if d==p)
    a = Permutation(g.tolist())
    gb = g.tobytes()
    for ti,t in enumerate(invol):
        orbs = pair_orbits(gb,t)
        if len(orbs)==1:
            continue
        viable = [h for h,num in targets.items() if num and all(h%len(o)==0 for o in orbs)]
        if not viable:
            continue
        # The edge stabilizer of order 40320 is already counted. Its
        # two-point orbit distinguishes it from the second index-1100 row.
        if min(map(len,orbs))<=2 and 40320 in viable:
            viable.remove(40320)
        if not viable:
            continue
        b = Permutation(list(t))
        if any(H.contains(b) and H.contains(a) for _,_,H,_ in found):
            continue
        H = PermutationGroup([a,b])
        h = int(H.order())
        if h not in viable:
            continue
        ix = N//h
        for o in sorted(orbs,key=len):
            objects = subset_orbit(o,ix)
            if len(objects)==ix:
                break
        else:
            continue
        arr = np.frombuffer(b"".join(objects),np.uint8).reshape(ix,-1)
        marks = [int(np.count_nonzero(np.all(np.sort(v[arr],axis=1)==arr,axis=1)))
                 for v,_,_,_ in columns]
        assert sum(m*t[-1] for m,t in zip(marks,columns))==N
        omitted = tuple((c,d,diag,w) for c,((_,d,diag,w),m) in enumerate(zip(columns,marks))
                        if not m)
        D = sum(t[-1] for t in omitted)
        print("Found subgroup order",h,"index",ix,"seed",sorted(o),"D",D,
              "delta",Fraction(D,N),"margin",325*D-89*N,
              "omitted (column,order,diagonal,mass)",omitted,flush=True)
        found.append((h,ix,H,D))
        targets[h]-=1
        if not any(targets.values()):
            break
    print("Cyclic prime",p,"unfilled targets",targets,flush=True)
    if p==11:
        # Distinct subgroups containing this Sylow 11 cannot be conjugate:
        # each M11 contains the full ambient Sylow normalizer of order 55.
        for h,ix,H,_ in found:
            if h!=7920:
                continue
            units = {tuple(v) for j,v in enumerate(powers(g)) if gcd(j,11)==1}
            normal = 0
            for z in H.generate_schreier_sims(af=True):
                z = np.asarray(z)
                normal += tuple(z[g[np.argsort(z)]]) in units
            assert normal==55==next(d*m for _,d,m,_ in columns if d==11)
print("New rows:",[(h,k,D) for h,k,_,D in found])
print("If H omits both 7 and 11, the certified omitted mass is",
      sum(w for _,d,_,w in columns if d in (7,11)), "/",
      N, "=", Fraction(sum(w for _,d,_,w in columns if d in (7,11)),N))
```
