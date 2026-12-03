```python
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from math import comb, gcd, prod
from fractions import Fraction
from time import monotonic

@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))
T=triang(0,7)
assert len(T)==len(set(T))==132
E=(1,3,5)
# Independent Laurent exponents in each half: 5 seed diagonals, then z.
zero=(0,)*6
one={zero:1}
def tmul(P,Q):
    R=Counter()
    for a,c in P.items():
        for b,d in Q.items():
            R[tuple(x+y for x,y in zip(a,b))]+=c*d
    return R
@cache
def arc(t,a,b):
    if b-a==1: return one
    if (a,b) in T[t] or (a,b)==(0,7):
        s=(T[t]+((0,7),)).index((a,b))
        return {tuple(int(j==s) for j in range(6)):1}
    s,(u,v)=next((s,e) for s,e in enumerate(T[t]) for u,v in [e]
                 if a<u<b<v or u<a<v<b)
    i,j,k,l=sorted((a,b,u,v))
    P=tmul(arc(t,i,j),arc(t,k,l))+tmul(arc(t,i,l),arc(t,j,k))
    return {tuple(x-int(h==s) for h,x in enumerate(d)):c for d,c in P.items()}
arcs=tuple({p for i in E for p in ((0,i),(i,7),(i,i+2))})
D={(t,p):arc(t,*p) for t in range(132) for p in arcs}
mass={p:max(sum(D[t,p].values()) for t in range(132)) for p in arcs}
exmax=max(abs(x) for P in D.values() for d in P for x in d[:5])
assert min(d[5] for P in D.values() for d in P)>=0
W=512
base=1<<W
mask=base-1
U=tuple(1024**i for i in range(5))
D1={}
for key,P in D.items():
    R=Counter()
    for d,c in P.items(): R[sum(x*y for x,y in zip(d,U))]+=c<<(W*d[5])
    D1[key]=dict(R)
def unpack(d):
    v=[]
    for _ in U:
        x=(d+512)%1024-512
        d=(d-x)//1024
        v.append(x)
    assert d==0
    return tuple(v)
unit={0:1}
def mul(P,Q):
    if P==unit: return Q
    if Q==unit: return P
    R={}
    for i,a in P.items():
        for j,b in Q.items():
            d=i+j
            R[d]=R.get(d,0)+a*b
    return R
@cache
def pw(t,p,n):
    if not n: return unit
    return mul(D1[t,p],pw(t,p,n-1))
@cache
def digits(x):
    r=[]
    while x:
        r.append(x&mask)
        x>>=W
    return tuple(r)
@cache
def norm(row):
    h=min(((x&-x).bit_length()-1)//W for x in row if x)
    r=tuple(x>>(W*h) for x in row)
    g=0
    for p in r:
        for c in digits(p):
            g=gcd(g,c)
            if g==1: break
        if g==1: break
    return tuple(x//g for x in r),h,g
def half(m,locs):
    K=list(product(*(range(n+1) for n in m)))
    F=Counter()
    wit={}
    for t in range(132):
        opt=[[mul(pw(t,(0,i),h),pw(t,(i,7),n-h)) for h in range(n+1)]
             for i,n in zip(E,m)]
        sub=[mul(mul(opt[0][a],opt[1][b]),opt[2][c]) for a,b,c in K]
        for loc in locs:
            H=unit
            for i,n in zip(E,loc): H=mul(H,pw(t,(i,i+2),n))
            rows={}
            for s,P in enumerate(sub):
                for a,c in mul(P,H).items():
                    if a not in rows: rows[a]=[0]*len(K)
                    rows[a][s]=c
            for a,r in rows.items():
                v,h,g=norm(tuple(r))
                if v not in wit: wit[v]=(t,loc,unpack(a),h,g)
                F[v]+=1
    return K,F,wit

def search(m,locs):
    s=monotonic()
    lmax=tuple(map(max,zip(*locs)))
    assert exmax*(sum(m)+sum(lmax))<512
    bound=prod((2*mass[0,i]*mass[i,7])**n for i,n in zip(E,m))
    bound*=prod(mass[i,i+2]**(2*n) for i,n in zip(E,lmax))
    assert bound<base
    K,F,w=half(m,locs)
    print("m",m,"half-row occurrences / normalized types",sum(F.values()),len(F),
          "bound bits",bound.bit_length(),flush=True)
    wt=[prod(comb(n,j) for n,j in zip(m,k)) for k in K]
    groups=defaultdict(list)
    for v,n in F.items():
        V=v[::-1]  # reflection i -> 14-i; right uses complement allocation
        groups[sum(1<<j for j,x in enumerate(V) if x)].append((V,n))
    total=mixed=triples=split=0
    maxlen=gapmax=0
    best=gapwit=None
    def describe(u,V,lo,r):
        a,b=w[u],w[V[::-1]]
        pieces=[(K[j],digits(x*V[j]*wt[j])) for j,x in enumerate(u) if x*V[j]]
        return (("left",T[a[0]],a[1:]),("right in reflected labels",T[b[0]],b[1:]),
                ("q_min",lo+a[3]+b[3]-sum(m),"full",tuple(x*a[4]*b[4] for x in r)),
                ("normalized allocation contributions",pieces))
    for u,f in F.items():
        I=[(j,x*wt[j]) for j,x in enumerate(u) if x]
        support=sum(1<<j for j,x in I)
        for mask2,G in groups.items():
            if not (support&mask2): continue
            J=[(j,x) for j,x in I if (mask2>>j)&1]
            for V,n in G:
                parts=tuple(x*V[j] for j,x in J)
                r=digits(sum(parts))
                lo=next(j for j,x in enumerate(r) if x)
                r=r[lo:]
                rep=f*n
                total+=rep
                triples+=rep*max(0,len(r)-2)
                maxlen=max(maxlen,len(r))
                if 0 in r or any(b*b<a*c for a,b,c in zip(r,r[1:],r[2:])):
                    print("FAIL",describe(u,V,lo,r),flush=True)
                    return False
                if len(J)<2: continue
                mixed+=rep
                if len(r)>1:
                    ds=[digits(p) for p in parts]
                    modes=[(d.index(max(d)),len(d)-1-d[::-1].index(max(d))) for d in ds]
                    gap=max(a for a,b in modes)-min(b for a,b in modes)
                    if gap>0: split+=rep
                    if gap>gapmax:
                        gapmax=gap
                        gapwit=describe(u,V,lo,r)
                for a,b,c in zip(r,r[1:],r[2:]):
                    if best is None or b*b*best[1]<a*c*best[0]:
                        best=(b*b,a*c,describe(u,V,lo,r))
    print("PASS rows/mixed/interior triples/maxlen/disjoint-modal-interval rows/max gap:",
          total,mixed,triples,maxlen,split,gapmax,"sec",round(monotonic()-s,1),flush=True)
    if best: print("lowest mixed ratio",Fraction(best[0],best[1]),best[2],flush=True)
    if gapwit: print("max modal separation example",gapwit,flush=True)
    return True

locs=list(product(range(2),repeat=3))
start=monotonic()
for m in ((1,1,1),(1,2,1),(2,1,1),(1,1,2),(1,2,2),(2,1,2),(2,2,1)):
    if not search(m,locs): break
    norm.cache_clear()
    digits.cache_clear()
    if monotonic()-start>210: break
```
