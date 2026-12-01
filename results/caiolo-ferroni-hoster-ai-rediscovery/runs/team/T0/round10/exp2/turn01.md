```python
from itertools import combinations
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

def pts(m):
    return tuple(i for i in range(24) if m >> i & 1)

def mask(xs):
    return sum(1 << i for i in xs)

def image(m, p):
    s = 0
    while m:
        b = m & -m
        s |= 1 << p[b.bit_length()-1]
        m -= b
    return s

g = mask((11,9,7,6,5,1,0))
rows = [(g << i) | (1 << 23) for i in range(12)]
words = [0]
for w in rows:
    words += [u ^ w for u in words]
W = set(words)
assert len(W) == 4096 and all((a & b).bit_count()%2 == 0 for a in rows for b in rows)
octads = sorted((w for w in W if w.bit_count() == 8), key=pts)
O = octads[0]
hist = Counter((O & w).bit_count() for w in octads)
assert hist == {0:30, 2:448, 4:280, 8:1}
P = {j:next(w for w in octads if (w & O).bit_count()==j) for j in (0,2,4)}
print("weight enumerator", sorted(Counter(w.bit_count() for w in W).items()))
print("ordered pairs (zero-based)", pts(O), {j:pts(w) for j,w in P.items()}, flush=True)

def choices(j,c):
    return [(mask(a),mask(b)) for a in combinations(pts(O & ~P[j]),c)
            for b in combinations(pts(P[j] & ~O),4)]

def variations(signs):
    z = [v for v in signs if v]
    return sum(a != b for a,b in zip(z,z[1:]))

def sturm(gamma):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(gamma)),t,domain=sp.QQ)
    sq = p.sqf_part()
    seq = [tuple(map(int,s.clear_denoms(convert=True)[1].all_coeffs())) for s in sq.sturm()]
    vm = variations([((v[0]>0)-(v[0]<0)) * (-1)**(len(v)-1) for v in seq])
    vz = variations([(v[-1]>0)-(v[-1]<0) for v in seq])
    return int(sq.degree()), vm, vz, seq

def at(v,q):
    a,b=q.numerator,q.denominator
    z,d=0,1
    for h in v:
        z=z*a+h*d
        d*=b
    return z

def evaluate(j,C,D):
    A = pts(((1<<24)-1) ^ (C|D))
    n,r = len(A),12-C.bit_count()
    N = 1<<n
    def compress(w):
        return sum(((w>>e)&1)<<i for i,e in enumerate(A))
    def subset_log(words0,dim):
        z = np.zeros(N,dtype=np.int32)
        ids = [compress(w) for w in words0]
        assert len(set(ids))==len(ids)==1<<dim
        z[ids]=1
        for i in range(n):
            b=1<<i
            q=z.reshape(-1,2*b)
            q[:,b:]+=q[:,:b]
        assert np.all(z>0) and np.all((z & (z-1))==0)
        tab=np.zeros((1<<dim)+1,dtype=np.int16)
        tab[1<<np.arange(dim+1)]=np.arange(dim+1)
        return tab[z]

    # The self-dual parent gives the cycle space by shortening on D,
    # and the row space independently by shortening on C.
    nullity=subset_log((w for w in W if not w&D), n-r)
    pc=np.fromiter((i.bit_count() for i in range(N)),np.int16,count=N)
    rank=pc-nullity
    assert np.array_equal(rank,r-subset_log((w for w in W if not w&C),r)[::-1])
    U,V=compress(O),compress(P[j])
    assert (U&V).bit_count()==j and U.bit_count()==8-C.bit_count() and V.bit_count()==4
    assert rank[U]==U.bit_count()-1 and all(rank[U^(1<<i)]==rank[U] for i in pts(U))
    B=(N-1)^V
    assert rank[B]==r-1 and all(rank[B|(1<<i)]==r for i in pts(V))

    flat=np.ones(N,dtype=bool)
    for i in range(n):
        b=1<<i
        q=rank.reshape(-1,2*b)
        flat.reshape(-1,2*b)[:,:b] &= q[:,:b] < q[:,b:]
    layers=[np.flatnonzero(flat & (rank==i)).astype(np.int32) for i in range(r+1)]
    assert layers[0].tolist()==[0] and layers[-1].tolist()==[N-1]

    # flag[k][F,S] counts chains of ranks S in (bottom,F).
    # In parallel, aug[k] computes F* directly by Proposition 4.6.
    flag=[np.ones((1,1),dtype=np.int64)]
    aug=[np.ones((1,1),dtype=np.int64)]
    for k in range(1,r+1):
        highs=layers[k]
        f=np.ones((len(highs),1<<(k-1)),dtype=np.int64)
        u=np.zeros((len(highs),k+1),dtype=np.int64)
        for l in range(k):
            lo=layers[l]
            gap=k-l
            for start in range(0,len(highs),128):
                sl=slice(start,start+128)
                hi=highs[sl]
                inc=csr_matrix((hi[:,None] & lo[None,:])==lo[None,:],dtype=np.int64)
                if l:
                    f[sl,1<<(l-1):1<<l]=inc@flag[l]
                a=(inc@aug[l]) * (-1)**(gap+1)
                for off in range(gap+1):
                    u[sl,off:off+l+1]+=a
        flag.append(f)
        aug.append(u)
    h=flag[r][0].copy()
    for i in range(r-1):
        b=1<<i
        q=h.reshape(-1,2*b)
        q[:,b:]-=q[:,:b]
    assert min(h)>=0
    d=r-1
    gamma=[0]*(d//2+1)
    for s in range(1<<(d-1)):
        if not s & (s<<1):
            gamma[s.bit_count()]+=int(h[((1<<d)-1)^s])
    H=[sum(gamma[i]*comb(d-2*i,k-i) for i in range(len(gamma))
           if 0<=k-i<=d-2*i) for k in range(d+1)]
    H2=np.zeros(r+1,dtype=np.int64)
    for l,a in enumerate(aug):
        H2[r-l:]+=(-1)**(r-l)*a.sum(axis=0)
    assert H+[0]==H2.tolist()
    sf,vm,vz,seq=sturm(gamma)
    if vm-vz!=sf or gamma[0]<=0:
        print("CANDIDATE",j,hex(C),hex(D),gamma,H,seq,vm,vz,flush=True)
    return tuple(gamma),H,(sf,vm,vz),seq

cache={}
for j in P:
    for c in (3,4):
        C,D=choices(j,c)[0]
        data=cache[j,C,D]=evaluate(j,C,D)
        print("LEX j,c,C,D,G,sf/V-/V0",j,c,hex(C),hex(D),data[0],data[2],flush=True)

# Lift A8 and the 16 translations to actual verified code automorphisms.
# A pair of outside points is identified, relative to a base point, by
# the first-octad tetrads that complete it to intersection-four octads.
inside=pts(O)
outside=pts(((1<<24)-1)^O)
ref=outside[0]
meet4=[w for w in octads if (w&O).bit_count()==4]
def signature(a,b):
    return tuple(sorted(w&O for w in meet4 if (w>>a)&(w>>b)&1))
sig={a:{signature(a,b):b for b in outside if b!=a} for a in outside}
assert all(len(k)==15 for k in sig.values())
def lift(p,target):
    q=list(p)
    q[ref]=target
    for s,b in sig[ref].items():
        q[b]=sig[target][tuple(sorted(image(t,p) for t in s))]
    assert len(set(q))==24 and all(image(w,q) in W for w in rows)
    return tuple(q)
def compose(p,q):
    return tuple(p[i] for i in q)
I=tuple(range(24))
trans=[lift(I,a) for a in outside]
gens=[]
for i in inside[2:]:
    a,b=inside[:2]
    p=list(I)
    p[a],p[b],p[i]=b,i,a
    gens.append(lift(p,ref))
group=[I]
seen={I}
for p in group:
    for h in gens:
        q=compose(h,p)
        if q not in seen:
            seen.add(q)
            group.append(q)
assert len(group)==20160
records=[]
for j,T in P.items():
    pre=defaultdict(list)
    for h in trans:
        inv=tuple(h.index(i) for i in I)
        pre[image(T,inv)].append(h)
    stab=[compose(h,p) for p in group for h in pre.get(image(T,p),())]
    assert len(set(stab))*hist[j]==16*20160
    for c in (3,4):
        seen=set()
        sizes=[]
        for C,D in choices(j,c):
            if (C,D) in seen:
                continue
            orbit={(image(C,p),image(D,p)) for p in stab}
            assert not seen.intersection(orbit)
            seen.update(orbit)
            sizes.append(len(orbit))
            if (j,C,D) not in cache:
                cache[j,C,D]=evaluate(j,C,D)
            g,H,cert,seq=cache[j,C,D]
            records.append((j,c,C,D,len(orbit),g,cert,seq))
            print("ORBIT j,c,C,D,size,G,(sf,V-,V0)", j,c,hex(C),hex(D),len(orbit),g,cert,flush=True)
        assert len(seen)==comb(8-j,c)*comb(8-j,4)
        print("COVER j,c,|stab|,sizes,total",j,c,len(stab),sizes,len(seen),flush=True)

# Find simple rational cuts separating every gamma polynomial at a given rank.
for c in (3,4):
    R=[row for row in records if row[1]==c]
    gs={row[5] for row in R}
    deg=len(R[0][5])-1
    cuts={}
    if all(row[6][0]==row[6][1]-row[6][2]==deg for row in R):
        for weight in range(2,181):
            for a in range(1,weight):
                q=Fraction(-a,weight-a)
                counts=set()
                for *_,g,cert,seq in R:
                    vs=[at(v,q) for v in seq]
                    if not vs[0]:
                        break
                    counts.add(cert[1]-variations([(x>0)-(x<0) for x in vs]))
                    if len(counts)>1:
                        break
                else:
                    k=counts.pop()
                    if 0<k<deg and k not in cuts:
                        vals=[at(v[::-1],q) for v in gs]
                        cuts[k]=(str(q),min(vals),max(vals))
            if len(cuts)==deg-1:
                break
    print("RANK,distinct G,common cuts (q,min/max denominator^degree*G(q))",
          12-c,len(gs),sorted(cuts.items()),flush=True)
```
