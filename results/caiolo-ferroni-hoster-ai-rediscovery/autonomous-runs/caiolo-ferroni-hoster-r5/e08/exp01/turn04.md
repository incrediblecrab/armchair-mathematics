```python
from functools import cache
from itertools import permutations
from collections import Counter
from math import comb, factorial
import sympy as sp
import time

start = time.monotonic()
x, u = sp.symbols("x u")
N = 9
full = (1 << N)-1
def mask(indices):
    return sum(1 << i for i in indices)

# Two Pappus lines 012,345; intersections 6,7,8 of the cross-lines.
# The Pappus line 678 is relaxed, so 678 is a basis.
lines = {mask(t) for t in ((0,1,2),(3,4,5),(0,4,6),(3,1,6),
                            (0,5,7),(3,2,7),(1,5,8),(4,2,8))}
R = [min(3,b.bit_count())-(b in lines) for b in range(full+1)]
assert all((a&b).bit_count()<=1 for a in lines for b in lines if a!=b)
bits = [tuple(i for i in range(N) if b>>i&1) for b in range(full+1)]
def proper(b):
    a=b
    while a:
        a=(a-1)&b
        yield a
subs = [tuple(proper(b)) for b in range(full+1)]
cl = [mask(i for i in range(N) if R[b | (1<<i)]==R[b]) for b in range(full+1)]
co = [mask(i for i in bits[b] if R[b ^ (1<<i)]<R[b]) for b in range(full+1)]
# Degrees in the 3-line hypergraph are 3 on 0..5 and 2 on 6..8.
group = []
for p in permutations(range(6)):
    for q in permutations(range(6,9)):
        z=p+q
        if {mask(z[i] for i in bits[b]) for b in lines}==lines:
            group.append(tuple(mask(z[i] for i in b) for b in bits))
reps = [m for m in range(full+1) if min(g[m] for g in group)==m]
def marks(m):
    stab = [g for g in group if g[m]==m]
    return [i for i in range(N) if not m>>i&1 and min(g[1<<i] for g in stab)==1<<i]

@cache
def gamma(m,n):
    c = tuple(1+(m>>i&1) for i in range(N))
    assert all(v>h for v,h in zip(n,c))
    sz = [b.bit_count()+(m&b).bit_count() for b in range(full+1)]
    ranks = [s+r for s,r in zip(sz,R)]
    r = ranks[-1]
    K = r*(sum(n).bit_length()+1)+2
    Q = 1<<K
    free = mask(i for i in range(N) if n[i]==c[i]+1)
    red = [(a^(co[a]&free),sz[co[a]&free]+(co[a]&free).bit_count()) for a in range(full+1)]
    @cache
    def weights(b,z):
        if not b:
            return (1,)
        bit=b&-b
        i=bit.bit_length()-1
        w=weights(b^bit,z&~bit)
        h=c[i]-(1 if z&bit else 0)
        if h==0:
            return w
        v=n[i]
        out=list(w)+[0]*h
        for j,t in enumerate(w):
            out[j+1]+=t*v
        if h==2:
            vv=comb(v,2)
            for j,t in enumerate(w):
                out[j+2]+=t*vv
        return tuple(out)
    @cache
    def rows(b):
        cnt={}
        for a in subs[b]:
            e=b^a
            w=weights(e,e&cl[a])
            core,off=red[a]
            for t,v in enumerate(w,off):
                cnt[core,t]=cnt.get((core,t),0)+v
        return tuple((a,t,ranks[a]+t,v) for (a,t),v in cnt.items())
    @cache
    def fh(b,k):
        s=ranks[b]+k
        if s==0:
            return 1,1
        V=[0]*s
        for j in range(k+1):
            C=comb(k,j)
            for a,t,l,v in rows(b):
                V[l+j]+=C*v*fh(a,t+j)[0]
            if j<k:
                V[ranks[b]+j]+=C*fh(b,j)[0]
        T=U=0
        for d in range(1,s+1):
            v=V[s-d] if d%2==0 else -V[s-d]
            T+=v
            U+=v<<(K*d)
        h,rem=divmod(T-U,Q-1)
        assert not rem and h>0
        return h-U,h
    h=fh(*red[full])[1]
    H=tuple((h>>(K*j))&(Q-1) for j in range(r))
    assert H==H[::-1] and h>>(K*r)==0
    g=[]
    for j in range((r-1)//2+1):
        g.append(H[j]-sum(v*comb(r-1-2*i,j-i) for i,v in enumerate(g)))
    mu=0
    for b in range(full+1):
        if R[b]==3:
            v=(-1)**(3+b.bit_count())
            for i in range(N):
                v*=comb(n[i]-(b>>i&1),c[i])
            mu+=v
    assert min(g)>0 and g[0]==mu
    rows.cache_clear()
    fh.cache_clear()
    weights.cache_clear()
    return tuple(g)

def poly(g):
    return sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)
@cache
def count(g):
    f=poly(g).sqf_part()
    return f.degree(),int(f.count_roots(-sp.oo,0))
def disc(g):
    h,f=poly(g).primitive()
    return int(f.discriminant())*int(h)**(2*f.degree()-2)
def discriminant(A,B):
    L=2*len(A)-4
    at=lambda z: tuple(a+z*b for a,b in zip(A,B))
    dif=[disc(at(z)) for z in range(L+1)]
    out=[0]*(L+1)
    basis=[1]
    for k in range(L+1):
        a=dif[0]*(factorial(L)//factorial(k))
        for j,v in enumerate(basis):
            out[j]+=a*v
        basis=[v-k*w for v,w in zip([0]+basis,basis+[0])]
        dif=[v-w for w,v in zip(dif,dif[1:])]
    assert sum(v*(L+1)**i for i,v in enumerate(out))==factorial(L)*disc(at(L+1))
    return sp.Poly.from_list(out[::-1],u,domain=sp.ZZ).primitive()[1]
def isolate(f):
    assert not f.is_zero
    if f.TC()>0 and min(f.all_coeffs())>=0:
        return []
    return [ab for ab,k in f.intervals(inf=0,eps=sp.Rational(1,8))]
def incpage(n,j,k):
    return tuple(v+k*(i==j) for i,v in enumerate(n))

print("non-Pappus: group",len(group),"threshold orbits",len(reps),
      "by weight",sorted(Counter(m.bit_count() for m in reps).items()),
      "marked orbits",sum(len(marks(m)) for m in reps),flush=True)
hist=Counter()
roots=Counter()
for m in reps:
    for inc in ((0,1,5,32) if m in (7,11,448) else (0,)):
        n=tuple(2+(1+inc)*(m>>i&1) for i in range(N))
        A=gamma(m,n)
        deg,neg=count(A)
        roots[inc==0,deg,neg]+=1
        if deg!=neg:
            print("RECHECK BY INVERSE",m,n,A,flush=True)
        for j in marks(m):
            B=tuple(h-a for a,h in zip(A,gamma(m,incpage(n,j,1))))
            assert min(B)>=0
            D=discriminant(A,B)
            crit=isolate(D)+isolate(sp.Poly(A[-1]+u*B[-1],u,domain=sp.ZZ))
            tests={0}
            for lo,hi in crit:
                tests.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
            for z in sorted(tests):
                g=tuple(a+z*b for a,b in zip(A,B))
                deg,neg=count(g)
                if deg!=neg:
                    print("RECHECK BY INVERSE",m,incpage(n,j,z),g,deg,neg,flush=True)
            hist[inc==0,D.degree(),min(D.all_coeffs())>0,len(crit),len(tests)]+=1
            if inc==32 and j==marks(m)[0]:
                assert gamma(m,incpage(n,j,13))==tuple(a+13*b for a,b in zip(A,B))
                print("matched ray",m,"page",j,"A",A,"B",B,"disc degree",D.degree(),
                      "critical roots",len(crit),flush=True)
print("baseline/expanded roots (baseline, squarefree gamma degree, negative count)",sorted(roots.items()))
print("ray histogram (baseline, disc degree, positive coefficients, critical roots, samples)",sorted(hist.items()))
print("rays",sum(hist.values()),"gamma evaluations",gamma.cache_info().misses,
      "seconds",round(time.monotonic()-start,2))
```
