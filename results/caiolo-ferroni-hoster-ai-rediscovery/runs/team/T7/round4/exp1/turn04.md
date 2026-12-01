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

def new_type(seen, m, lines, w):
    colors = tuple(w) + tuple(-s.bit_count() for s in lines)
    g = nx.Graph()
    g.add_nodes_from((i, {"c":v}) for i,v in enumerate(colors))
    for j,L in enumerate(lines,m):
        g.add_edges_from((j,b.bit_length()-1) for b in bits(L))
    key = tuple(sorted((c,tuple(sorted(colors[j] for j in g[i])))
                       for i,c in enumerate(colors)))
    for h in seen[key]:
        if nx.is_isomorphic(g,h,node_match=lambda a,b:a["c"]==b["c"]):
            return False
    seen[key].append(g)
    return True

cores = {2:[()]}
for m in range(2,8):
    nxt,seen = [],defaultdict(list)
    for old in cores[m]:
        ls = list(old)
        for i,j in combinations(range(m),2):
            s = (1<<i)|(1<<j)
            if not any(s&L==s for L in old):
                ls.append(s)
        def grow(start,used,chosen):
            v = tuple(sorted([L for L in old if L not in chosen] +
                             [L|(1<<m) for L in chosen]))
            if new_type(seen,m+1,v,(1,)*(m+1)):
                nxt.append(v)
            for k in range(start,len(ls)):
                if not used & ls[k]:
                    grow(k+1,used|ls[k],chosen+(ls[k],))
        grow(0,0,())
    cores[m+1]=nxt

def compositions(t,m):
    if not m:
        if not t:
            yield ()
        return
    for v in range(1,t-m+2):
        for rest in compositions(t-v,m-1):
            yield (v,)+rest

def seeds(rank):
    for n in range(rank,rank+4):
        d = n-rank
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
                    for w in compositions(size,m):
                        if not new_type(seen,m,ls,w):
                            continue
                        cls = [1<<i for i,v in enumerate(w) for _ in range(v)] + [0]*(n-size)
                        rd = [min(d,s.bit_count(),2) if any(s&L==s for L in ls)
                              else min(d,s.bit_count()) for s in range(1<<m)]
                        proj = [0]*(1<<n)
                        for s in range(1,1<<n):
                            b=s&-s
                            proj[s]=proj[s^b]|cls[b.bit_length()-1]
                        e=(1<<n)-1
                        r=np.array([s.bit_count()-d+rd[proj[e^s]] for s in range(e+1)],
                                   dtype=np.int64)
                        if all(r[(1<<i)|(1<<j)]==2 for i,j in combinations(range(n),2)):
                            yield (n,ls,w),r

W = np.zeros((16,3),dtype=np.int64)
for s in range(16):
    if s & (s>>1):
        continue
    v=15^s
    u=v
    while True:
        W[u,s.bit_count()] += (-1)**((u^v).bit_count())
        if not u:
            break
        u=(u-1)&v

def local(r,Z=None):
    assert r[-1]==5
    flat=np.ones(len(r),dtype=bool)
    for i in range(len(r).bit_length()-1):
        b=1<<i
        v=r.reshape(-1,2*b)
        flat.reshape(-1,2*b)[:,:b] &= v[:,:b]<v[:,b:]
    flat[-1]=False
    X=np.flatnonzero(flat)
    rr=r[X]
    F=np.zeros((len(X),16),dtype=np.int64)
    F[0,0]=1
    for j in range(1,5):
        lo,hi=np.flatnonzero(rr<j),np.flatnonzero(rr==j)
        inc=((X[hi,None]&X[lo])==X[lo]).astype(np.int64)
        b=1<<(j-1)
        F[hi,b:2*b]=inc@F[lo,:b]
    if Z is None:
        Z=X
    G=(r[Z[:,None]|X]<5).astype(np.int64)@(F@W)
    assert np.min(G)>=0
    return Z,G

def add(r,p,h):
    return np.concatenate((r,np.minimum(r+1,r[np.arange(len(r))|p|(1<<h)])))

def record(dst,arr,meta,Z):
    for j,row in enumerate(arr):
        g=tuple(map(int,row))
        if g!=(0,0,0) and g not in dst:
            dst[g]=(meta,int(Z[j]))

old,coeff = {},{}
cnt5,cnt4=Counter(),Counter()
total5=0
for spec,r in seeds(5):
    Z,g=local(r)
    cnt5[spec[0]]+=1
    total5+=len(Z)
    record(old,g,spec,Z)
assert sum(cnt5.values())==244 and len(old)==1054
print("H not containing p: simple rank-five census",dict(cnt5),
      "proper flat tests",total5,"distinct nonzero triples",len(old),flush=True)

# If p lies in the hyperplane H, its old part is F plus p, with
# F a rank-four flat of N. Only the directions anchored in F matter.
pairs=tests=0
for spec,r0 in seeds(4):
    n=spec[0]
    p=1<<n
    cnt4[n]+=1
    r=np.concatenate((r0,r0+1))
    Z,g00=local(r)
    record(coeff,g00,(spec,(),0),Z)
    one=[]
    for h in range(n):
        v=add(r,p,h)
        g1=local(v,Z)[1]
        one.append((v,g1))
        record(coeff,g1-g00,(spec,(h,),1),Z)
    for h,k in combinations(range(n),2):
        g11=local(add(one[h][0],p,k),Z)[1]
        mix=g11-one[h][1]-one[k][1]+g00
        record(coeff,mix,(spec,(h,k),3),Z)
        pairs+=1
        tests+=len(Z)
        if h==0 and k==1:
            v22=add(add(add(one[h][0],p,h),p,k),p,k)
            assert np.array_equal(local(v22,Z)[1],
                                  g00+2*(one[h][1]+one[k][1]-2*g00)+4*mix)
print("H containing p: simple rank-four restrictions",dict(cnt4),
      "anchors pairs",pairs,"(restriction,anchor pair,old prefix closure) cases",tests,
      "distinct nonzero coefficient triples",len(coeff),flush=True)

def ev(g,q):
    a,b,c=g
    i,d=q.numerator,q.denominator
    return a*d*d-b*i*d+c*i*i

def sgn_surd(x,y,D):
    if D==0 or y==0:
        return (x>0)-(x<0)
    if x==0 or (x>0)==(y>0):
        return 1 if y>0 else -1
    z=x*x-y*y*D
    return ((z>0)-(z<0))*(1 if x>0 else -1)

def bounds(table):
    polys=list(table)
    print("component minima",tuple(min(g[i] for g in polys) for i in range(3)))
    for d in (6,8,9,10,11,12,13,14):
        print("  max d^2 Q(-1/d)",d,max((ev(g,Fraction(1,d)),g) for g in polys))
    mid=next((Fraction(i,d) for d in range(1,101) for i in range(1,d+1)
              if all(ev(g,Fraction(i,d))<0 for g in polys)),None)
    if mid is None:
        print("No rational separator through denominator 100")
        return
    print("  simplest tested strict separator t =", -mid)
    for outer,sign in [(Fraction(0),-1),(Fraction(1),1)]:
        inner=mid
        assert any(ev(g,outer)>=0 for g in polys)
        for _ in range(50):
            q=(inner+outer)/2
            if all(ev(g,q)<0 for g in polys):
                inner=q
            else:
                outer=q
        g=next(g for g in polys if ev(g,outer)>=0)
        a,b,c=g
        D=b*b-4*a*c
        assert c>0 and D>0
        # Exact simultaneous check at q=(b+sign*sqrt(D))/(2c).
        def at_root(other):
            A,B,C=other
            return sgn_surd(4*c*c*A-2*c*b*B+C*(b*b+D),
                            sign*(2*b*C-2*c*B),D)
        assert all(at_root(other)<=0 for other in polys)
        print("  sharp endpoint for q=-t:", ("lower" if sign<0 else "upper"),
              "from triple",g,"D",D,"witness",table[g],
              "#tight triples",sum(at_root(other)==0 for other in polys))

for name,table in [("all unextended rank-five restrictions",old),
                   ("coefficients at p-containing hyperplanes",coeff),
                   ("combined sufficient separator",old|coeff)]:
    print(name,len(table))
    bounds(table)
```
