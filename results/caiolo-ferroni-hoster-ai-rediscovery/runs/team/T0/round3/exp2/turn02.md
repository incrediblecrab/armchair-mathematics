```python
from math import comb
from fractions import Fraction
from itertools import product
from functools import cache
import numpy as np

def expand(g,d):
    return tuple(sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)
                     if j <= i <= d-j) for i in range(d+1))

@cache
def K(k):
    return tuple((-1)**j*comb(k-j,j) for j in range(k//2+1))

def single(n,s):
    # Upper-interval recursion: (F*)^{-1} H* = (zeta^rev)^sgn.
    # Work in complements, so flats correspond to cyclic primal subsets.
    b = n-s
    def rk(a,e):
        return min(3,min(2,a)+e)
    intervals = {}
    bottoms = []
    for a in range(s+1):
        for e in range(b+1):
            t = rk(a,e)
            if (a and rk(a-1,e)<t) or (e and rk(a,e-1)<t):
                continue
            l = a+e-t
            if l==0:
                continue
            g = [(-1)**(l+1)*v for v in K(l-1)]
            for (u,v),(p,h) in intervals.items():
                if u>a or v>e:
                    continue
                gap = l-p
                assert gap>0
                w = (-1)**(gap+1)*comb(a,u)*comb(e,v)
                for i,z in enumerate(K(gap)):
                    wz = w*z
                    for j,y in enumerate(h):
                        g[i+j] += wz*y
            intervals[a,e] = (l,tuple(g))
            if l==n-3:
                assert comb(s,a)*comb(b,e)==1
                bottoms.append(tuple(g))
    assert len(bottoms)==1
    return bottoms[0]

def direct_sample():
    # Theorem 4.9 on actual labeled flats; no occupancy or line-additivity assumption.
    m,h,k = 6,3,4
    n = m+h+k
    r,d = n-3,n-4
    N = 1<<n
    E = N-1
    lines = [(1<<m)-1,((1<<h)-1)<<m,((1<<k)-1)<<(m+h)]
    lines += [(1<<((i+j)%m))|(1<<(m+i))|(1<<(m+h+j))
              for i,j in product(range(h),range(k))]
    def primal(T):
        if T.bit_count()<=2:
            return T.bit_count()
        return 2 if any((T & L)==T for L in lines) else 3
    rank = [F.bit_count()-3+primal(E^F) for F in range(N)]
    levels = [[] for _ in range(r+1)]
    for F,q in enumerate(rank):
        if all(rank[F|(1<<i)]>q for i in range(n) if not F>>i&1):
            levels[q].append(F)
    idx = [np.array(row,dtype=np.intp) for row in levels]
    flag = [0]*(1<<d)
    flag[0] = 1
    def go(mask,last,zeta):
        for j in range(last+1,r):
            t = mask | 1<<(j-1)
            val = zeta[idx[j]]
            flag[t] = sum(val)
            if j<d:
                f = np.zeros(N,dtype=object)
                f[idx[j]] = val
                for bit in range(n):
                    w = 1<<bit
                    B = f.reshape(-1,2*w)
                    B[:,w:] += B[:,:w]
                go(t,j,f)
    go(0,0,np.ones(N,dtype=object))
    for j in range(d):
        for S in range(1<<d):
            if S>>j&1:
                flag[S] -= flag[S^(1<<j)]
    assert min(flag)>=0
    g = [0]*(d//2+1)
    for S in range(1<<(d-1)):
        if not S&(S<<1):
            g[S.bit_count()] += flag[((1<<d)-1)^S]
    print("labeled flats by rank:",[len(row) for row in levels])
    print("direct gamma:",g,"direct H:",expand(g,d))
    return tuple(g)

sample = direct_sample()

cutden = {
    13: [Fraction(1,128),Fraction(1,16),Fraction(1,2)],
    16: [Fraction(1,1024),Fraction(1,64),Fraction(1,8),Fraction(1,2),2],
    17: [Fraction(1,2048),Fraction(1,64),Fraction(1,16),Fraction(1,4),1],
    20: [Fraction(1,8192),Fraction(1,256),Fraction(1,32),Fraction(1,16),Fraction(1,4),1,4],
    21: [Fraction(1,16384),Fraction(1,256),Fraction(1,64),Fraction(1,16),Fraction(1,4),Fraction(1,2),2],
    24: [Fraction(1,65536),Fraction(1,1024),Fraction(1,128),Fraction(1,32),Fraction(1,16),Fraction(1,4),Fraction(1,2),1,8],
}

def value(g,c,j):
    D = len(g)-1
    if c is None:
        assert j==D
        return g[-1]
    p,q = c.numerator,c.denominator
    return (-1)**j*sum(z*(-p)**i*q**(D-i) for i,z in enumerate(g))

for m,h,k in product((6,10,14),(0,),(0,)):
    for h,k in ((3,4),(5,5)):
        n = m+h+k
        g0 = single(n,0)
        sizes = range(3,n)
        delta = {s:tuple(y-x for x,y in zip(g0,single(n,s))) for s in sizes}
        if n==13:
            assert sample==tuple(x+delta[m][j]+delta[h][j]+delta[k][j]+h*k*delta[3][j]
                                 for j,x in enumerate(g0))
        cap = comb(n,2)
        cuts = [0,*cutden[n],None]
        assert len(cuts)==len(g0)
        grid_worst, pack_worst = None,None
        raw_min = None
        for j,c in enumerate(cuts):
            z = value(g0,c,j)
            v = {s:value(delta[s],c,j) for s in sizes}
            assert z>0
            grid = z+sum(min(0,v[s]) for s in (m,h,k))+h*k*min(0,v[3])
            # Min over profiles of pair cost <= i, by peeling off their last line.
            opt = [0]*(cap+1)
            take = [0]*(cap+1)
            for i in range(1,cap+1):
                opt[i],take[i] = min([(0,0)]+[(opt[i-comb(s,2)]+v[s],s)
                                       for s in sizes if comb(s,2)<=i])
            pack = z+opt[-1]
            assert 0<pack<=grid<=z
            raw_min = pack if raw_min is None else min(raw_min,pack)
            gmargin,pmargin = Fraction(grid,z),Fraction(pack,z)
            if grid_worst is None or gmargin<grid_worst[0]:
                grid_worst = (gmargin,str(c))
            if pack_worst is None or pmargin<pack_worst[0]:
                i = cap
                profile = []
                while take[i]:
                    s = take[i]
                    profile.append(s)
                    i -= comb(s,2)
                pack_worst = (pmargin,str(c),profile)
        print("n",n,"min signed bound",raw_min,
              "min ratio to uniform over grid:",grid_worst,
              "over pair budget:",pack_worst,flush=True)
```
