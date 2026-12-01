```python
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction
import networkx as nx
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def new_type(seen,m,lines,w):
    colors = tuple(w)+tuple(-L.bit_count() for L in lines)
    G = nx.Graph()
    G.add_nodes_from((i,{"c":v}) for i,v in enumerate(colors))
    for j,L in enumerate(lines,m):
        G.add_edges_from((j,b.bit_length()-1) for b in bits(L))
    key = tuple(sorted((c,tuple(sorted(colors[j] for j in G[i])))
                       for i,c in enumerate(colors)))
    if any(nx.is_isomorphic(G,H,node_match=lambda a,b:a["c"]==b["c"])
           for H in seen[key]):
        return False
    seen[key].append(G)
    return True

cores = {2:[()]}
for m in range(2,7):
    nxt,seen = [],defaultdict(list)
    for old in cores[m]:
        lines = list(old)
        for i,j in combinations(range(m),2):
            s = (1<<i)|(1<<j)
            if not any(s&L==s for L in old):
                lines.append(s)
        def grow(start,used,chosen):
            v = tuple(sorted([L for L in old if L not in chosen] +
                             [L|(1<<m) for L in chosen]))
            if new_type(seen,m+1,v,(1,)*(m+1)):
                nxt.append(v)
            for k in range(start,len(lines)):
                if not used & lines[k]:
                    grow(k+1,used|lines[k],chosen+(lines[k],))
        grow(0,0,())
    cores[m+1] = nxt

def comps(t,m):
    if not m:
        if not t:
            yield ()
        return
    for v in range(1,t-m+2):
        for rest in comps(t-v,m-1):
            yield (v,)+rest

def rank4(spec):
    n,ls,w = spec
    m,d = len(w),n-4
    cls = [1<<i for i,v in enumerate(w) for _ in range(v)] + [0]*(n-sum(w))
    rd = [min(d,s.bit_count(),2) if any(s&L==s for L in ls) else min(d,s.bit_count())
          for s in range(1<<m)]
    z = [0]*(1<<n)
    for s in range(1,len(z)):
        b = s&-s
        z[s] = z[s^b]|cls[b.bit_length()-1]
    return np.array([s.bit_count()-d+rd[z[(len(z)-1)^s]] for s in range(len(z))],
                    dtype=np.int64)

def seeds():
    for n in range(4,8):
        d = n-4
        for m in range(n+1):
            if (d,m) in ((0,0),(1,1)) or (d==2 and m>=2):
                shapes = [()]
            elif d==3 and m>=3:
                shapes = [L for L in cores[m] if (1<<m)-1 not in L]
            else:
                continue
            for ls in shapes:
                seen = defaultdict(list)
                for size in range(m,n+1):
                    for w in comps(size,m):
                        if new_type(seen,m,ls,w):
                            spec = n,ls,w
                            r = rank4(spec)
                            if all(r[(1<<i)|(1<<j)]==2 for i,j in combinations(range(n),2)):
                                yield spec,r

def weights(q):
    W = np.zeros((1<<q,3),dtype=np.int64)
    for s in range(16):
        if s & (s>>1):
            continue
        v = ((1<<q)-1)^s
        u = v
        while True:
            W[u,s.bit_count()] += (-1)**((u^v).bit_count())
            if not u:
                break
            u = (u-1)&v
    return W
W4,W5 = weights(4),weights(5)

def flag_rows(r):
    flat = np.ones(len(r),dtype=bool)
    for i in range(len(r).bit_length()-1):
        b = 1<<i
        v = r.reshape(-1,2*b)
        flat.reshape(-1,2*b)[:,:b] &= v[:,:b]<v[:,b:]
    flat[-1] = False
    fs = np.flatnonzero(flat)
    rr = r[fs]
    q = int(r[-1])-1
    F = np.zeros((len(fs),1<<q),dtype=np.int64)
    F[0,0] = 1
    for j in range(1,q+1):
        lo,hi = np.flatnonzero(rr<j),np.flatnonzero(rr==j)
        subs = ((fs[hi,None]&fs[lo])==fs[lo]).astype(np.int64)
        b = 1<<(j-1)
        F[hi,b:2*b] = subs@F[lo,:b]
    return fs,F

def local(r,Z=None):
    fs,F = flag_rows(r)
    if Z is None:
        Z = fs
    return Z,(r[Z[:,None]|fs]<5).astype(np.int64)@(F@W4)

def full(r):
    return flag_rows(r)[1].sum(axis=0)@W5

def coloop(r):
    return np.concatenate([r,r+1])

def add(r,p,h):
    return np.concatenate([r,np.minimum(r+1,r[np.arange(len(r))|p|(1<<h)])])

def triple(g):
    return tuple(map(int,g))

def signed(g,i,d):
    a,b,c = g
    return a*d*d-b*i*d+c*i*i

# Complete the bounded-multiplicity separator calculation for all seeds.
# For p-containing H the possible restriction is F+p with 0,1,2 directions.
# A flag picks at most one singleton clone per line before swallowing the line.
# The resulting multiaffine interpolation uses no ranks of large extensions.
actual = {}
cases = Counter()
for spec,r0 in seeds():
    n = spec[0]
    p = 1<<n
    r = coloop(r0)
    Z,g00 = local(r)
    ones = [add(r,p,h) for h in range(n)]
    inc = [local(v,Z)[1]-g00 for v in ones]
    for h,k in combinations(range(n),2):
        mix = local(add(ones[h],p,k),Z)[1]-g00-inc[h]-inc[k]
        for a in range(3):
            for b in range(3):
                rows = g00+a*inc[h]+b*inc[k]+a*b*mix
                cases[n] += len(rows)
                for z,g in zip(Z,rows):
                    v = triple(g)
                    if any(v):
                        actual.setdefault(v,(spec,h,k,a,b,int(z)))
print("bounded p-containing cases",dict(cases),"nonzero triples",len(actual),
      "max 100S(-1/10)",max((signed(g,1,10),g) for g in actual),flush=True)

# These two previously certified extremal triples suffice to intersect with
# the whole unextended census, which covers H not containing p.
pool = actual.copy()
pool.setdefault((20,295,298),"unextended census")
pool.setdefault((0,1,8),"Boolean coatom")
def sgn_surd(x,y,D):
    if not y or not D:
        return (x>0)-(x<0)
    if not x or (x>0)==(y>0):
        return 1 if y>0 else -1
    z = x*x-y*y*D
    return ((z>0)-(z<0))*(1 if x>0 else -1)
for outer,sgn in [(Fraction(0),-1),(Fraction(1),1)]:
    inner = Fraction(1,9)
    assert all(signed(g,1,9)<0 for g in pool)
    for _ in range(48):
        q = (inner+outer)/2
        if all(signed(g,q.numerator,q.denominator)<0 for g in pool):
            inner=q
        else:
            outer=q
    g = next(g for g in pool if signed(g,outer.numerator,outer.denominator)>=0)
    a,b,c = g
    D = b*b-4*a*c
    def at_root(other):
        A,B,C = other
        return sgn_surd(4*c*c*A-2*c*b*B+C*(b*b+D),
                        sgn*(2*b*C-2*c*B),D)
    assert all(at_root(other)<=0 for other in pool)
    print("bounded q=-t endpoint",sgn,"triple",g,"D",D,
          "witness",pool[g],"tight triples",[u for u in pool if at_root(u)==0])
    if g in actual:
        spec,h,k,i,j,z = actual[g]
        n=spec[0]
        # Realize H with old part F and p in the seed N=F+q_old.
        # If z contains p, order p first then z-p then q_old (K empty).
        # Otherwise order z then q_old then p (K=z+q_old, provided z<F).
        r0=rank4(spec)
        assert z&(1<<n) or z!=(1<<n)-1
        Hrank=coloop(r0)
        M=coloop(coloop(r0))
        for anchor,count in [(h,i),(k,j)]:
            for _ in range(count):
                Hrank=add(Hrank,1<<n,anchor)
                M=add(M,1<<(n+1),anchor)
        assert triple(local(Hrank,np.array([z]))[1][0])==g
        print("  direct finite realization full G",triple(full(M)),flush=True)

# Realize both obstructions to enlarging the unbounded common-cut interval
# in ONE ordering. F=U_{2,5} + two coloops h,k; N=F+q; M starts as N+p.
# Place q first, then 0,h,k, then p, then the rest. The two hyperplanes
# N and cl(F+p) have prefix closures K={q,0,h,k} and empty, respectively.
rF = np.array([min(2,(s&31).bit_count())+(s>>5).bit_count() for s in range(128)])
rN = coloop(rF)
K = 225
assert triple(local(rN,np.array([K]))[1][0])==(0,1,8)
rh,rm = coloop(rF),coloop(rN)
def bilinear(r,p,get):
    a = get(r)
    x,y = get(add(r,p,5))-a,get(add(r,p,6))-a
    xy = get(add(add(r,p,5),p,6))-a-x-y
    check=add(add(add(add(r,p,5),p,5),p,6),p,6)
    assert np.array_equal(get(check),a+2*x+2*y+4*xy)
    return [triple(u) for u in (a,x,y,xy)]
SH=bilinear(rh,128,lambda r:local(r,np.array([0]))[1][0])
MG=bilinear(rm,256,full)
assert SH[-1]==(4,41,35) and SH[1]==SH[2]
def eval2(coefs,a,b):
    return tuple(sum(u[j]*v for u,v in zip(coefs,(1,a,b,a*b))) for j in range(3))
print("N=U2,5 + 3 coloops, K=225: coefficients of (1,a,b,ab)")
print("  S_cl(F+p)",SH,"100S(-1/10) coeffs",[signed(g,1,10) for g in SH])
print("  full G",MG)
m = next(m for m in range(1000) if signed(eval2(SH,m,m),1,10)>=0)
for k in (m-1,m):
    s,g = eval2(SH,k,k),eval2(MG,k,k)
    a,b,c = g
    print("  equal line multiplicities",k,"S",s,"100S(-1/10)",signed(s,1,10),
          "full G",g,"Delta",b*b-4*a*c)
```
