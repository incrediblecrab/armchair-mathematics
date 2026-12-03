```python
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import sympy as sp

# For binary translation schemes, convolution splits can be computed exactly
# by Walsh transforms. Also test the dual scheme; it need not be isomorphic.
def walsh(a):
    t = np.asarray(a, dtype=np.int64).copy()
    n = t.size
    h = 1
    while h < n:
        v = t.reshape(-1, 2, h)
        a, b = v[:, 0].copy(), v[:, 1].copy()
        v[:, 0], v[:, 1] = a+b, a-b
        h *= 2
    return t

def canon(a):
    _, reps, inv = np.unique(a, return_index=True, return_inverse=True)
    order = np.argsort(reps)
    return np.argsort(order)[inv], reps[order]

def close(seed):
    colors, reps = canon(seed)
    n = len(colors)
    while len(reps) <= 12:
        old = len(reps)
        H = [walsh(colors == j) for j in range(old)]
        for i in range(old):
            for j in range(1, i+1):
                counts = walsh(H[i]*H[j])
                assert not np.any(counts % n)
                counts //= n
                if not np.array_equal(counts, counts[reps][colors]):
                    colors, reps = canon(colors*(n+1) + counts)
                    if len(reps) > 12:
                        return None
        if len(reps) == old:
            return colors, reps, np.array(H).T
    return None

def quotient_tensor(H, k, mult):
    H, k, mult = (np.asarray(z, dtype=object) for z in (H,k,mult))
    n, r = sum(k), len(k)
    W = H.T*mult
    assert np.array_equal(W @ H, n*np.diag(k))
    P = []
    for i in range(r):
        Z = W @ (H[:,i,None]*H)
        assert not np.any(Z % (n*k[:,None]))
        P.append(Z // (n*k[:,None]))
    P = np.asarray(P, dtype=np.int64)
    assert np.all(P >= 0)
    assert np.array_equal(P[0], np.eye(r, dtype=int))
    assert np.array_equal(P.sum(axis=0), np.tile(np.asarray(k, dtype=int),(r,1)))
    assert np.array_equal(P[:,0,:], np.diag(np.asarray(k, dtype=int)))
    return P

x = sp.symbols("x")
X = sp.Poly(x, x, domain=sp.QQ)
O = X**0

@lru_cache(None)
def compare(b,c):
    d,k = len(b),b[0]
    a = tuple(k-B-C for B,C in zip(b+(0,), (0,)+c))
    f,g = O,X-a[0]
    for j in range(1,d+1):
        f,g = g,(X-a[j])*g-b[j-1]*c[j-1]*f
    f = g.exquo(X-k)
    roots = f.intervals(eps=sp.Rational(1,2**20))
    assert len(roots)==d and all(m==1 for iv,m in roots)
    l,h = roots[-1][0]
    z = sp.ceiling(l)
    if z <= h and f.eval(z)==0: l=h=z
    S = [0*O,O]
    for j in range(1,d):
        v = k*O+(X-k)*S[j]+c[j-1]*(S[j]-S[j-1])
        S.append(S[j]+v.mul_ground(sp.Rational(1,b[j])))
    v = k*O+(X-k)*S[d]+c[-1]*(S[d]-S[d-1])
    assert v.monic()==f

    def sign(p):
        u,w = l,h
        if u==w: return int(sp.sign(p.eval(u)))
        if p.is_zero: return 0
        common = f.gcd(p)
        if common.degree() and common.count_roots(u,w): return 0
        while True:
            lo=hi=0
            for t in p.all_coeffs():
                v=(lo*u,lo*w,hi*u,hi*w)
                lo,hi=min(v)+t,max(v)+t
            if lo>0: return 1
            if hi<0: return -1
            u,w=f.refine_root(u,w,steps=6)

    def test(i,e): return sign(i*i*S[e]-e*e*S[i])
    return f,(l,h),S,test(d-1,d),[
        (i,test(i,d-1),test(i,d),test(i,i+2)) for i in range(d//2+1,d-1)]

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

stats=defaultdict(Counter)
found_arrays=defaultdict(set)
closest={}
tail={}
def scan(group,name,P,reps):
    C=stats[group]
    r=len(P)
    C["scheme_presentations"]+=1
    pos=[tuple(sum(1<<int(j) for j in np.flatnonzero(row)) for row in M) for M in P]
    unions=[(0,)*r]
    for mask in range(1,1<<(r-1)):
        C["unions"]+=1
        low=mask&-mask
        rows=tuple(a|b for a,b in zip(unions[mask^low],pos[low.bit_length()]))
        unions.append(rows)
        parts,seen,front=[1],1,1
        while front:
            nxt=0
            for j in bits(front): nxt|=rows[j]
            front=nxt&~seen
            if front:
                parts.append(front)
                seen|=front
        d=len(parts)-1
        if d<5: continue
        C["D>=5"]+=1
        assert parts[1]==mask<<1
        rel=list(bits(mask<<1))
        M=P[rel].sum(axis=0)
        J=[list(bits(t)) for t in parts]
        Q=np.column_stack([M[:,j].sum(axis=1) for j in J])
        if any(np.any(Q[j]!=Q[j[0]]) for j in J): continue
        L=Q[[j[0] for j in J]]
        b=tuple(map(int,L.diagonal(1)))
        c=tuple(map(int,L.diagonal(-1)))
        C["DR"]+=1
        C["disconnected_DR"]+=int(seen!=(1<<r)-1)
        C["multi_DR"]+=int(len(rel)>1)
        found_arrays[group].add((b,c))
        f,(u,v),S,end,tests=compare(b,c)
        C[("larger_D","endpoint_tie","larger_D-1")[end+1]]+=1
        code=tuple(int(reps[t]) for t in rel)
        if end>0 and (b,c) not in tail:
            tail[b,c]=(name,code,(u,v),tuple(i*i/S[i].eval(u) for i in range(d//2+1,d+1)) if u==v else None)
        for i,p,q,step in tests:
            C["interior_tests"]+=1
            C["loss_to_both"]+=int(max(p,q)<0)
            C["two_step_drop"]+=int(step>0)
            gaps=[i*i*S[e]-e*e*S[i] for e in (d-1,d)]
            if min(p,q)>0:
                C["counterexample"]+=1
                print("COUNTEREXAMPLE:",name,"relation least members",code,
                      "intersection array",b,c,"theta1 polynomial + isolator",f.as_expr(),(u,v),
                      "i",i,"positive gaps",
                      [g.eval(u) if u==v else g.as_expr() for g in gaps],flush=True)
            if u==v and len(rel)>1:
                ratio=min(i*i*S[e].eval(u)/(e*e*S[i].eval(u)) for e in (d-1,d))
                if group not in closest or ratio>closest[group][0]:
                    closest[group]=(ratio,name,code,b,c,u,i,tuple(g.eval(u) for g in gaps))

seed_stats=defaultdict(Counter)
def batch(group,space,seeds):
    seen=set()
    for tag,seed in seeds:
        U=seed_stats[group]
        U["seeds"]+=1
        out=close(seed)
        if out is None:
            U["rank>12"]+=1
            continue
        colors,reps,H=out
        r=len(reps)
        if r<6:
            U["rank<6"]+=1
            continue
        key=colors.astype(np.uint8).tobytes()
        if key in seen:
            U["identical_partition"]+=1
            continue
        seen.add(key)
        U["accepted"]+=1
        _,ix,inv=np.unique(H,axis=0,return_index=True,return_inverse=True)
        ix=np.sort(ix)
        assert len(ix)==r and reps[0]==ix[0]==0 and np.count_nonzero(colors==0)==1
        H0=H[ix]
        _,counts=np.unique(inv,return_counts=True)
        mult=counts[inv[ix]]
        k=np.bincount(colors)
        P=quotient_tensor(H0,k,mult)
        scan(group+" primal",(space,tag,"primal"),P,reps)
        dual=H0.T*mult
        assert not np.any(dual % k[:,None])
        P2=quotient_tensor(dual//k[:,None],mult,k)
        scan(group+" dual",(space,tag,"dual"),P2,ix)

def basis(rows):
    piv={}
    for v in rows:
        for i in sorted(piv,reverse=True):
            if (v>>i)&1: v^=piv[i]
        if v:
            h=v.bit_length()-1
            for i in piv:
                if (piv[i]>>h)&1: piv[i]^=v
            piv[h]=v
    return [piv[i] for i in sorted(piv,reverse=True)]

def unit_images(n,rows):
    piv={v.bit_length()-1:v for v in basis(rows)}
    free=[j for j in range(n) if j not in piv]
    def pack(v):
        for j in sorted(piv,reverse=True):
            if v>>j&1: v^=piv[j]
        return sum(((v>>h)&1)<<i for i,h in enumerate(free))
    return np.array([pack(1<<i) for i in range(n)]),1<<len(free)

def drop(n,rows,shorten):
    if shorten:
        w=next((v for v in rows if v>>(n-1)),0)
        rows=[v^w if v>>(n-1) else v for v in rows]
    return n-1,basis(v&((1<<(n-1))-1) for v in rows)

def golay_seeds(U,N):
    a=np.arange(N)
    base=(a==0).astype(int)+2*np.isin(a,U)
    yield "units",base
    for t in range(1,6):
        w=int(np.bitwise_xor.reduce(U[:t]))
        yield ("singleton prefix-sum",t),base+4*(a==w)
        if t>=2:
            yield ("marked prefix units",t),base+4*np.isin(a,U[:t])
    for mask in [0x149f,0x149f^(0x149f<<1),(1<<12)-1,0x555555]:
        yield ("marked units by mask",hex(mask)),base+4*np.isin(a,[u for j,u in enumerate(U) if mask>>j&1])
    yield "first two units individualized",base+4*(a==U[0])+8*(a==U[1])

extended=basis([0x149f<<j for j in range(11)]+[(1<<24)-1])
assert len(extended)==12 and all(v.bit_count()%4==0 for v in extended)
for t in range(6):
    for p in range(t+1):
        n,rows=24,extended
        for j in range(t):
            n,rows=drop(n,rows,j>=p)
        U,N=unit_images(n,rows)
        assert len(set(map(int,U)))==n and min(U)>0
        batch("Golay",("extended binary Golay","punctures",p,"then shortenings",t-p),
              golay_seeds(U,N))
    print("finished total deletions",t,flush=True)

# The binary symmetric-bilinear-forms scheme uses congruence classes of
# symmetric matrices: rank and whether the form is alternating. Its dual
# is the quadratic-forms scheme. Also test marked rank-one translation.
def binary_rank(rows):
    piv={}
    for v in rows:
        while v:
            j=v.bit_length()-1
            if j not in piv:
                piv[j]=v
                break
            v^=piv[j]
    return len(piv)

for m in (3,4,5):
    pairs=[(i,j) for i in range(m) for j in range(i,m)]
    N=1<<len(pairs)
    diag=sum(1<<h for h,(i,j) in enumerate(pairs) if i==j)
    base=[]
    for z in range(N):
        rows=[0]*m
        for h in bits(z):
            i,j=pairs[h]
            rows[i]|=1<<j
            rows[j]|=1<<i
        base.append(2*binary_rank(rows)+int(bool(z&diag)))
    base=np.array(base)
    a=np.arange(N)
    top_row=sum(1<<h for h,(i,j) in enumerate(pairs) if i==0)
    batch("symmetric forms",("Sym",m,"over F2"),[
        ("congruence",base),
        ("distinguish E00",base+32*(a==1)),
        ("mark first coordinate vector in radical",base+32*((a&top_row)==0))])

for g,c in seed_stats.items(): print("closures",g,dict(c))
for g,c in stats.items():
    print(g,dict(c),"distinct arrays",len(found_arrays[g]))
print("Combined distinct intersection arrays:",len(set().union(*found_arrays.values())))
for a,t in tail.items(): print("D-1 winner:",a,t)
for g,t in closest.items(): print("Closest rational-theta multi-relation case:",g,t)
```
