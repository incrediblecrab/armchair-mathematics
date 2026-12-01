```python
from math import comb
from fractions import Fraction
from itertools import accumulate, combinations
import sympy as sp

t = sp.Symbol("t")
def poly(p):
    return sp.Poly.from_list(list(p[::-1]), t, domain=sp.ZZ)

def gamma(h):
    d = len(h)-1
    v = list(h)
    p = []
    for j in range(d//2+1):
        p.append(v[j])
        for k in range(d-2*j+1):
            v[k+j] -= p[-1]*comb(d-2*j,k)
    assert not any(v)
    return tuple(p)

def add(p,q,k=1):
    return tuple(a+k*b for a,b in zip(p,q))

A = [[1],[1]]
for r in range(2,25):
    p=A[-1]
    A.append([(j+1)*(p[j] if j<len(p) else 0)+(r-j)*(p[j-1] if j else 0)
              for j in range(r)])

def uniform(n,r):
    h = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for k in range(1,r-j):
            for i,z in enumerate(A[j]):
                h[k+i] += w*z
    return gamma(h)

def single(n,m):
    o=n-m
    def rk(a,b):
        return a+b-3+min(3,min(2,m-a)+o-b)
    rows=[]
    for a in range(m+1):
        for b in range(o+1):
            r=rk(a,b)
            if (a<m and rk(a+1,b)==r) or (b<o and rk(a,b+1)==r):
                continue
            if r==0:
                rows.append((a,b,r,[1]))
                continue
            top=(a,b)==(m,o)
            diff=[0]*(r+2)
            for c,d,s,f in rows:
                if c<=a and d<=b:
                    gap=r-s
                    w=(-1 if gap%2==0 else 1)*comb(a,c)*comb(b,d)
                    for i,z in enumerate(f):
                        diff[i]+=w*z
                        diff[i+gap+1-int(top)]-=w*z
            f=list(accumulate(diff))[:r+1-int(top)]
            assert f==f[::-1]
            if top:
                return gamma(f)
            rows.append((a,b,r,f))

def verify(n):
    r=n-3
    g=(r-1)//2
    E=gamma(A[r])
    G=poly(E)
    U=uniform(n,r)
    C={m:add(single(n,m),U,-1) for m in range(3,n-1)}
    assert C[3]==tuple(-x for x in E)
    assert add(U,C[n-2])==uniform(n-1,r)
    near=[set(range(n-2)),{0,n-2,n-1}]
    a,b,c,d=range(n-4,n)
    mixed=[set(range(n-4)),{0,a,b,c},{1,d,a},{2,d,b},{3,d,c}]
    hists=[]
    for blocks in [near,mixed]:
        assert all(len(s&u)<=1 for s,u in combinations(blocks,2))
        hists.append({m:sum(len(s)==m for s in blocks) for m in C})
    def correction(h):
        return tuple(sum(h[m]*C[m][j] for m in C) for j in range(g+1))
    candidates=list(map(correction,hists))
    pair={m:comb(m,2) for m in C}
    out={m:comb(m-1,2) for m in C}
    intervals=G.intervals(eps=sp.Rational(1,2**192))
    assert len(intervals)==g and all(hi<0 and mult==1 for (lo,hi),mult in intervals)
    targets=[(g-j,iv) for j,(iv,_) in enumerate(intervals)]+[(0,None)]
    results=[]
    for i,iv in targets:
        if iv is None:
            v=[0]*g+[1]
            err=[0]*(g+1)
        else:
            lo,hi=iv
            B=1<<180
            a,b=int(sp.floor(B*lo)),int(sp.ceiling(B*hi))
            M=max(abs(a),abs(b))
            v=[(-1)**(i-1)*a**j*B**(g-j) for j in range(g+1)]
            err=[0]+[(b-a)*j*M**(j-1)*B**(g-j) for j in range(1,g+1)]
        def val(p):
            return sum(x*y for x,y in zip(p,v))
        def sign(p):
            w=val(p)
            if iv is None or not any(p) or abs(w)>sum(abs(x)*y for x,y in zip(p,err)):
                return (w>0)-(w<0)
            P=poly(p)
            l,h=iv
            if l!=h and G.gcd(P).count_roots(l,h):
                return 0
            while l!=h and P.count_roots(l,h):
                l,h=G.refine_root(l,h,eps=(h-l)/2**32)
            return (-1)**(i-1)*int(sp.sign(P.eval((l+h)/2)))
        def ratiofloor(p,K):
            k=K*val(p)//val(U)
            def compare(j):
                return sign(tuple(K*x-j*y for x,y in zip(p,U)))
            while compare(k)<0:
                k-=1
            while compare(k+1)>=0:
                k+=1
            return k
        assert sign(U)>0 and sign(C[3])<=0
        K=1<<48
        w={m:ratiofloor(C[m],K) for m in C}
        worst_pair={2:Fraction(0)}
        worst_out={2:Fraction(0)}
        for m in C:
            worst_pair[m]=min(worst_pair[m-1],Fraction(w[m],pair[m]))
            worst_out[m]=min(worst_out[m-1],Fraction(w[m],out[m]))
        def fmul(k,x):
            return k*x.numerator//x.denominator

        for mode,ref in enumerate(candidates):
            cutoff=ratiofloor(ref,K)+1
            if mode==0:
                assert sign(tuple(-x for x in ref))>=0
            for L in C:
                h=dict.fromkeys(C,0)
                h[L]=1
                def certify(j,p,b,score,distinct):
                    while j>=4 and (pair[j]>p or out[j]>b):
                        j-=1
                    if mode and distinct+(j-2)<3:
                        return
                    lower=score+max(fmul(p,worst_pair[j]),fmul(b,worst_out[j]))
                    if lower>=cutoff:
                        return
                    if j==3:
                        k=min(p//3,b)
                        if mode and distinct+int(k>0 and L!=3)<3:
                            return
                        h[3]+=k
                        assert sign(add(correction(h),ref,-1))>=0,(n,i,mode,h.copy())
                        h[3]-=k
                        return
                    old=h[j]
                    for k in range(min(p//pair[j],b//out[j])+1):
                        h[j]=old+k
                        certify(j-1,p-k*pair[j],b-k*out[j],score+k*w[j],
                                distinct+int(k>0 and j!=L))
                    h[j]=old
                certify(L,comb(n,2)-pair[L],comb(n-L,2),w[L],1)
        ps=[add(U,ref) for ref in candidates]
        assert all(sign(p)>0 for p in ps)
        results.append((i,*(ratiofloor(p,10**9) for p in ps)))
    worst=[min(results[:-1],key=lambda z:z[k]) for k in (1,2)]
    print(n,"simultaneous extrema certified for",len(targets),"objectives;",
          "unrestricted worst (i,floor1e9)",(worst[0][0],worst[0][1]),
          "three-long-size worst (i,floor1e9)",(worst[1][0],worst[1][2]),
          "exact minimum leading coefficients",[U[-1]+ref[-1] for ref in candidates],flush=True)

for n in (22,23,24):
    verify(n)
```
