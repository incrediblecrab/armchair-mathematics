```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd, isqrt, log, prod
from time import monotonic
import numpy as np
import sympy as s

# Cross-check using the actual six integer coefficients of Phi_j mod f,
# without a finite-field fingerprint. Include both totient cases.
start = monotonic()
x = s.Symbol("x")
radii = (F(25,9),)*2 + (F(3,5),)*4
V = [int(sum(prod(q) for q in combinations(radii,k))) for k in range(1,6)]
P = [0]+[int(sum(z**k for z in radii)) for k in range(1,5)]
I = [0]+[int(sum(z**(-k) for z in radii)) for k in range(1,5)]

def outside(co):
    w = [z*3**(6-i)*5**i for i,z in enumerate(co)][::-1]
    while len(w)>1:
        u,v = w[0],w[-1]
        if abs(u)<=abs(v):
            return False
        w = [u*h-v*j for h,j in zip(w[:-1],w[:0:-1])]
        g = reduce(gcd,w)
        w = [h//g for h in w]
    return True

def windows(co):
    D = 1<<35
    disks = []
    M,E = F(1),F(1)
    for z in np.roots(co):
        u,v = round(z.real*D),round(z.imag*D)
        a = [(1,0)]
        for i,k in enumerate(co[1:],1):
            b = [(h*u-j*v,h*v+j*u) for h,j in a]+[(0,0)]
            b[0] = (b[0][0]+k*D**i,b[0][1])
            for l,(h,j) in enumerate(a,1):
                b[l] = b[l][0]+h,b[l][1]+j
            a = b
        H=4
        while H*max(map(abs,a[1])) <= sum((abs(h)+abs(j))*H**i
                                           for i,(h,j) in enumerate(a) if i!=1):
            H*=2
            assert H<=16384
        assert all((u-w)**2+(v-y)**2>(H+J)**2 for w,y,J in disks)
        disks.append((u,v,H))
        L=isqrt(u*u+v*v)
        lo,hi=F(L-H,D),F(L+1+H,D)
        assert hi<1 or lo>1
        M*=max(1,lo)
        E/=1-(hi if hi<1 else 1/lo)
    def cutoff(k):
        a=int(k*log(float(E))/log(float(M)))
        target=E**k
        while M**(a+1)<=target:
            a+=1
        while M**a>target:
            a-=1
        return a
    return cutoff(2),cutoff(8)

survivors=[]
for a in range(V[0]+1):
    for e in range(-V[4],V[4]+1):
        for b in range(-V[1],V[1]+1):
            if abs(a*a-2*b)>P[2]:
                continue
            for d in range(-V[3],V[3]+1):
                if abs(e*e-2*d)>I[2] or (a==e and b==d):
                    continue
                q,t=3*a*b-a**3,3*e*d-e**3
                low=max(-V[2],-((P[3]-q)//3),-((I[3]-t)//3))
                high=min(V[2],(P[3]+q)//3,(I[3]+t)//3)
                for c in range(low,high+1):
                    if (a,c,e)<(0,0,0):
                        continue
                    u,v=2+b+d+a+c+e,2+b+d-a-c-e
                    if min(u,v)<=0:
                        continue
                    if abs(a**4-4*a*a*b+2*b*b+4*a*c-4*d)>P[4]:
                        continue
                    if abs(e**4-4*e*e*d+2*d*d+4*e*c-4*b)>I[4]:
                        continue
                    co=(1,a,b,c,d,e,1)
                    if not outside(co):
                        continue
                    f=s.Poly.from_list(co,x,domain=s.ZZ)
                    if f.intervals() or not f.is_irreducible:
                        continue
                    A,L=windows(co)
                    survivors.append((co,A,L,u,v))
                    if (a,c,e)!=(0,0,0):
                        survivors.append(((1,-a,b,-c,d,-e,1),A,L,v,u))
assert len(survivors)==4839
K=max(t[2] for t in survivors)

# Independent exhaustive index bound via j/h, h=2*phi(j)/2^omega(j).
pr=list(s.primerange(2,30))
k=0
while 2*prod(F(p-1,2) for p in pr[:k+1])<=K:
    k+=1
J=int(F(K,2)*prod(F(2*p,p-1) for p in pr[:k]))
meta={}
for j in range(2,J+1):
    fs=s.factorint(j)
    ps=tuple(sorted(fs))
    phi=prod((p-1)*p**(a-1) for p,a in fs.items())
    h,rem=divmod(2*phi,1<<len(ps))
    assert not rem
    if h>K:
        continue
    plus=ps[0] if len(ps)==1 else 1
    minus=0 if j==2 else 1 if j%2 else plus if j%4==0 else ps[1] if len(ps)==2 else 1
    meta[j]=(h,phi,plus,minus,ps)
indices=sorted(meta,key=lambda j:(meta[j][0],j))
costs=[meta[j][0] for j in indices]
edges=[]
for j,(h,phi,_,_,ps) in meta.items():
    for p in ps:
        m=j
        while m%p==0:
            m//=p
            if m<=1 or (j==2*m and m%2):
                continue
            assert m in meta and phi>=2*meta[m][1]
            edges.append((max(h,meta[m][0]),j,m))
edges.sort()
ecosts=[h for h,_,_ in edges]
mirror=sorted({int(n) for d in range(1,7) for n in s.divisors(2**d-1) if n>1})
print("sextics, unrestricted index bound, window indices, ratio edges:",
      len(survivors),J,len(indices),len(edges),flush=True)

@lru_cache(None)
def radical_poly(ps):
    rad=prod(ps)
    degree=prod(p-1 for p in ps)
    pos,neg=[rad],[]
    for p in ps:
        pos,neg=pos+[d//p for d in neg],neg+[d//p for d in pos]
    # Object arrays use unbounded integers. Truncate the Mobius product
    # modulo x^(degree+1); invert 1-x^d by binary geometric products.
    a=np.zeros(degree+1,dtype=object)
    a[0]=1
    for d in pos:
        if d<=degree:
            a[d:]=a[d:]-a[:-d]
    for d in neg:
        while d<=degree:
            a[d:]=a[d:]+a[:-d]
            d*=2
    assert a[0]==a[-1]==1 and np.array_equal(a,a[::-1])
    return a

@lru_cache(None)
def terms(j):
    _,phi,_,_,ps=meta[j]
    g=j//prod(ps)
    a=radical_poly(ps)
    assert (len(a)-1)*g==phi
    parts=tuple((v,(np.flatnonzero(a==v)*g).tolist()) for v in set(a) if v)
    return sum(abs(v)*len(ds) for v,ds in parts),parts

@lru_cache(None)
def cyclo(j):
    from sympy.polys.specialpolys import dup_zz_cyclotomic_poly
    return s.Poly.from_list(dup_zz_cyclotomic_poly(j,s.ZZ),x,domain=s.ZZ)

def extend(seq,N,co):
    a,b,c,d,e=co[1:-1]
    for _ in range(6,N+1):
        seq.append(-a*seq[-1]-b*seq[-2]-c*seq[-3]-d*seq[-4]-e*seq[-5]-seq[-6])
    return seq

def exact_residues(co,needed):
    if not needed:
        return {}
    N=max(meta[j][1] for j in needed)
    H=max(terms(j)[0] for j in needed)
    # h_i is the top coefficient of x^i mod f. The other coefficients
    # are sums h_(i+t)+a*h_(i+t-1)+... for 1<=t<=5.
    top=extend([0,0,0,0,0,1],N+5,co)
    U=max(map(abs,top))*(1+sum(map(abs,co[1:-1])))
    bits=(2*U*H).bit_length()
    T=1<<bits
    # These are (x^i mod f)(T), NOT x^i modulo the integer f(T).
    table=extend([1<<(bits*i) for i in range(6)],N,co)
    result={}
    for j in needed:
        packed=sum(v*sum(map(table.__getitem__,ds)) for v,ds in terms(j)[1])
        vec=[]
        for _ in range(6):
            packed,digit=divmod(packed,T)
            if 2*digit>T:
                digit-=T
                packed+=1
            vec.append(digit)
        assert packed==0
        result[j]=tuple(vec)
    return result

stats=Counter()
def certify(co,n,m):
    S=cyclo(n)+cyclo(m)
    f=s.Poly.from_list(co,x,domain=s.ZZ)
    assert S.rem(f).is_zero
    delta=abs(meta[n][1]-meta[m][1])
    if delta:
        C=S.gcd(s.Poly(x**delta-1,x,domain=s.ZZ))
    else:
        C=s.Poly(1,x,domain=s.ZZ)
        for g,k in S.factor_list()[1]:
            if g.is_cyclotomic:
                C*=g**k
    Q=S.exquo(C*f)
    assert S==C*f*Q and Q.degree()>0
    print("COUNTEREXAMPLE",n,m,"f",f.as_expr(),"C",C.as_expr(),"Q",Q.as_expr(),flush=True)
    stats["certified hits"]+=1

for i,(co,A,L,u,v) in enumerate(survivors,1):
    short=indices[:bisect_right(costs,A)]
    keys={j:(meta[j][2]%u,meta[j][3]%v) for j in short}
    present=set(keys.values())
    short=[j for j in short if (-keys[j][0]%u,-keys[j][1]%v) in present]
    extra=[(j,m) for _,j,m in edges[bisect_right(ecosts,A):bisect_right(ecosts,L)]
           if not (meta[j][2]+meta[m][2])%u and not (meta[j][3]+meta[m][3])%v]
    special=[(n,2*n) for n in mirror if meta[n][1]>=12
             and max(meta[n][0],meta[2*n][0])>A
             and not (meta[n][2]+meta[2*n][2])%u and not (meta[n][3]+meta[2*n][3])%v]
    needed=set(short)
    for j,m in extra+special:
        needed.update((j,m))
    res=exact_residues(co,needed)
    stats["exact six-coefficient residues"]+=len(res)
    if i%200==1 and res:
        j=min(needed,key=lambda j:(abs(meta[j][1]-30),j))
        rr=cyclo(j).rem(s.Poly.from_list(co,x,domain=s.ZZ))
        assert res[j]==tuple(int(rr.nth(l)) for l in range(6))
        stats["independent long-division checks"]+=1
    seen=defaultdict(list)
    ns=Counter()
    nph=Counter()
    for j in short:
        key=keys[j]
        opp=(-key[0]%u,-key[1]%v)
        phi=meta[j][1]
        eq=nph[opp,phi]
        stats["unequal short comparisons"]+=ns[opp]-eq
        if phi>=12:
            stats["equal short comparisons"]+=eq
        for m in seen.get((opp,tuple(-z for z in res[j])),()):
            if phi!=meta[m][1] or phi>=12:
                certify(co,j,m)
        seen[key,res[j]].append(j)
        ns[key]+=1
        nph[key,phi]+=1
    for j,m in extra+special:
        if all(a==-b for a,b in zip(res[j],res[m])):
            certify(co,j,m)
    stats["unequal extra comparisons"]+=len(extra)
    stats["equal extra mirror comparisons"]+=len(special)
    if i%1000==0:
        print("completed",i,"seconds",round(monotonic()-start,1),flush=True)
assert stats["unequal short comparisons"]==3118938
assert stats["unequal extra comparisons"]==336117
print("exact integer remainder comparison complete",dict(stats),
      "hits",stats["certified hits"],"seconds",round(monotonic()-start,1))
```
