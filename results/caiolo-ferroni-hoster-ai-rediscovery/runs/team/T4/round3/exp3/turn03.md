```python
from math import comb, lcm
from fractions import Fraction as Q
from itertools import combinations, groupby

def gamma(n, s):
    m, r = n-s, n-3
    def rk(a,b):
        i,j = s-a,m-b
        return a+b-3+(min(3,i+j) if j else min(2,i))
    flats = sorted((rk(a,b),a,b) for a in range(s+1) for b in range(m+1)
                   if (a==s or rk(a+1,b)>rk(a,b))
                   and (b==m or rk(a,b+1)>rk(a,b)))
    flags = {}
    for k,a,b in flats:
        f = {0:1}
        for (i,j),(l,prior) in flags.items():
            if not l or i>a or j>b:
                continue
            bit, w = 1<<(l-1), comb(a,i)*comb(b,j)
            for mask,v in prior.items():
                key = mask|bit
                f[key] = f.get(key,0)+w*v
        flags[a,b] = k,f
    full = (1<<(r-1))-1
    beta = [flags[s,m][1].get(k,0) for k in range(full+1)]
    for j in range(r-1):
        for k in range(full+1):
            if k & (1<<j):
                beta[k] -= beta[k^(1<<j)]
    assert min(beta)>=0
    g = [0]*((r-1)//2+1)
    for k in range(1<<(r-2)):
        if not (k & (k<<1)):
            g[k.bit_count()] += beta[full^k]
    return tuple(g)

def direct_mixed(n, lines):
    E, r = (1<<n)-1, n-3
    L = [sum(1<<i for i in line) for line in lines]
    assert all((a&b).bit_count()<=1 for a,b in combinations(L,2))
    def primal(A):
        if A.bit_count()<3:
            return A.bit_count()
        return 2 if any((A&B)==A for B in L) else 3
    rank = [F.bit_count()-3+primal(E^F) for F in range(E+1)]
    aug = {}
    for F,k in enumerate(rank):
        if any(not (F>>i)&1 and rank[F|(1<<i)]==k for i in range(n)):
            continue
        p = [int(k==0)]+[0]*k
        if F:
            B = (F-1)&F
            while True:
                if B in aug:
                    gap = k-rank[B]
                    w = (-1)**(gap+1)
                    for i,v in enumerate(aug[B]):
                        for j in range(gap+1):
                            p[i+j] += w*v
                if not B:
                    break
                B = (B-1)&F
        aug[F] = p
    H = [0]*(r+1)
    for F,p in aug.items():
        gap = r-rank[F]
        for i,v in enumerate(p):
            H[i+gap] += (-1)**gap*v
    assert H.pop()==0
    return len(aug),tuple(H)

def expand(g, deg):
    H = [0]*(deg+1)
    for i,c in enumerate(g):
        for j in range(deg-2*i+1):
            H[i+j] += c*comb(deg-2*i,j)
    return tuple(H)

def shifted(p, v, h):
    return tuple(a+h*b for a,b in zip(p,v))

def integer_polys(n, base, delta):
    def rec(s, A, p, lines):
        if s==2:
            yield lines,p
            return
        c = comb(s,2)
        for h in range(A//c+1):
            yield from rec(s-1,A-h*c,shifted(p,delta[s],h),lines+(s,)*h)
    yield from rec(n-1,comb(n,2),base,())

def geometric_vertices(n, tab, delta):
    # Condition on one actual largest b-line. Every other s-line uses
    # at least C(s-1,2) distinct pairs outside it, as well as C(s,2) total.
    yield tab[0]
    for b in range(3,n):
        A,B = comb(n,2)-comb(b,2),comb(n-b,2)
        sizes = range(3,min(b,n-b+1)+1)
        w = {s:(comb(s,2),comb(s-1,2)) for s in sizes}
        p = tab[b]
        yield p
        for s,(c,e) in w.items():
            yield shifted(p,delta[s],min(Q(A,c),Q(B,e)))
        for s,t in combinations(sizes,2):
            c,e = w[s]
            f,g = w[t]
            det = c*g-f*e
            h,k = Q(A*g-f*B,det),Q(c*B-A*e,det)
            if h>=0 and k>=0:
                yield shifted(shifted(p,delta[s],h),delta[t],k)

def val(p,x):
    if x is None:
        return p[-1]
    a,b,d = x.numerator,x.denominator,len(p)-1
    return sum(c*a**i*b**(d-i) for i,c in enumerate(p))

def certify(n,base,delta,verts):
    N, d = comb(n,2),len(base)-1
    def bounds(x):
        # Unbounded integer knapsack, with unused pair budget allowed.
        weights = [(comb(s,2),val(v,x)) for s,v in delta.items()]
        lo,hi = [0]*(N+1),[0]*(N+1)
        for c,v in weights:
            for j in range(c,N+1):
                lo[j] = min(lo[j],lo[j-c]+v)
                hi[j] = max(hi[j],hi[j-c]+v)
        a,b = val(base,x)+lo[N],val(base,x)+hi[N]
        ys = [val(p,x) for p in verts]
        return (a,b),(min(ys),max(ys))
    cache = {x:bounds(x) for x in [Q(0),None]}
    for label,idx in [('integer pair budget',0),('fractional geometric bound',1)]:
        for numerators in [(4,), (4,5,6,7)]:
            grid = [-Q(j,4)*Q(2)**k for k in range(-24,13) for j in numerators]
            good = []
            for x in grid:
                if x not in cache:
                    cache[x] = bounds(x)
                a,b = cache[x][idx]
                if a>0 or b<0:
                    good.append((1 if a>0 else -1,x,a if a>0 else -b))
            blocks = [(sgn,list(block)) for sgn,block in groupby(good,key=lambda z:z[0])]
            if [s for s,_ in blocks] != [(-1)**i for i in range(d+1)]:
                continue
            cuts = [max(block,key=lambda z:Q(z[2],val(base,-z[1])))[1]
                    for _,block in blocks[1:-1]]
            mins = []
            for i,x in enumerate([Q(0),*cuts]):
                a,b = cache[x][idx]
                mins.append(a if i%2==0 else -b)
            mins.append(cache[None][idx][0])
            assert min(mins)>0
            print(label,"cuts",list(map(str,cuts)),"min signed scaled values at 0,cuts; min leading",
                  list(map(str,mins)),flush=True)
            break
        else:
            print(label,"no common certificate on grid; sign blocks",[s for s,_ in blocks],flush=True)

for n in range(10,15):
    tab = {s:gamma(n,s) for s in [0,*range(3,n)]}
    base = tab[0]
    delta = {s:tuple(v-u for u,v in zip(base,p)) for s,p in tab.items() if s}
    if n==10:
        lines = [(0,1,2,3,4),(0,5,6,7),(1,5,8),(2,6,9)]
        p = base
        for line in lines:
            p = shifted(p,delta[len(line)],1)
        count,H = direct_mixed(n,lines)
        assert expand(p,n-4)==H
        print("mixed example",lines,"flat count",count,"G",p,"H*",H,flush=True)
    count,worst = 0,None
    for lines,p in integer_polys(n,base,delta):
        count += 1
        assert min(p)>0
        for i in range(1,len(p)-1):
            item = Q(p[i]**2,p[i-1]*p[i+1]),lines,i
            if worst is None or item<worst:
                worst = item
    verts = set(geometric_vertices(n,tab,delta))
    print("n",n,"uniform G",base,"near-pencil G",tab[n-1],"integer count",count,
          "minimum adjacent-coefficient ratio (ratio,lines,index)",worst,
          "distinct geometric vertex polynomials",len(verts),flush=True)
    certify(n,base,delta,verts)
```
