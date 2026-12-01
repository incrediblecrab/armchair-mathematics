```python
from math import comb
from functools import cache
import sympy as sp

t = sp.Symbol("t")
def poly(p):
    return sp.Poly.from_list(p[::-1], t, domain=sp.ZZ)

def add(p,q,k=1):
    return tuple(a+k*b for a,b in zip(p,q))

def gamma(h):
    v = list(h)
    d = len(v)-1
    out = []
    for j in range(d//2+1):
        a = v[j]
        out.append(a)
        for k in range(d-2*j+1):
            v[j+k] -= a*comb(d-2*j,k)
    assert not any(v)
    return tuple(out)

A = [(1,), (1,)]
for r in range(2,25):
    p = A[-1]
    A.append(tuple((j+1)*(p[j] if j<len(p) else 0)
                   +(r-j)*(p[j-1] if j else 0) for j in range(r)))

def step(h,f,w,gap):
    for k in range(1,gap):
        for j,z in enumerate(f):
            h[k+j] += w*z

@cache
def circuit(a,q):
    # H* for a coloops and a circuit of size q, by the penultimate flat.
    h = [q-1] + [0]*(a+q-2)
    for i in range(a+1):
        for z in range(q-1):
            step(h,A[i+z],comb(a,i)*comb(q,z)*(q-z-1),a-i+q-z-1)
        if i<a:
            step(h,circuit(i,q),comb(a,i),a-i)
    return tuple(h)

def single(n,m):
    q = n-m
    h = [comb(n-1,3)-comb(m,3)] + [0]*(n-4)
    for j in range(m+1):
        for b in range(q+1):
            k = j+b
            mult = comb(m,j)*comb(q,b)
            if b and k>=4:
                # A spanning complement T: |mu(F,E)| from independent
                # triples minus pairs plus singles minus one. Noncyclic T
                # have weight zero. The lower interval is Boolean.
                w = comb(k-1,3)-comb(j,3)
                step(h,A[n-k],mult*w,k-3)
            elif not b and j>=3:
                step(h,circuit(m-j,q),mult*comb(j-1,2),j-2)
    return gamma(h)

def uniform(n,r):
    h = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        step(h,A[j],comb(n,j)*comb(n-j-1,r-j-1),r-j)
    return gamma(h)

def run(n):
    r=n-3
    g=(r-1)//2
    U=uniform(n,r)
    E=gamma(A[r])
    G=poly(E)
    C={m:add(single(n,m),U,-1) for m in range(3,n-1)}
    assert single(n,2)==U and C[3]==tuple(-x for x in E)
    assert add(U,C[n-2])==uniform(n-1,r)
    zero=(0,)*(g+1)
    unit={m:1<<(8*(m-3)) for m in C}
    def hist(code):
        return [(m,(code//u)%256) for m,u in unit.items() if (code//u)%256]
    @cache
    def corr(code):
        p=zero
        for m,k in hist(code):
            p=add(p,C[m],k)
        return p
    near=unit[n-2]+unit[3]
    mixed=unit[n-4]+unit[4]+3*unit[3]
    intervals=G.intervals(eps=sp.Rational(1,2**192))
    assert len(intervals)==g
    targets=[(g-j,iv) for j,(iv,mult) in enumerate(intervals)]
    targets.append((0,None))
    miss=[]
    mixed_miss=[]
    vals=[]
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
        def error(p):
            return sum(abs(x)*y for x,y in zip(p,err))
        def sign(p):
            w=val(p)
            if iv is None or abs(w)>error(p) or not any(p):
                return (w>0)-(w<0)
            P=poly(p)
            l,h=iv
            if l!=h and G.gcd(P).count_roots(l,h):
                return 0
            while l!=h and P.count_roots(l,h):
                l,h=G.refine_root(l,h,eps=(h-l)/2**32)
            return (-1)**(i-1)*int(sp.sign(P.eval((l+h)/2)))
        def floor_ratio(p):
            scale=10**9
            k=val(p)*scale//val(U)
            def comparison(k):
                return sign(tuple(scale*z-k*u for z,u in zip(p,U)))
            while comparison(k)<0:
                k-=1
            while comparison(k+1)>=0:
                k+=1
            return k
        N=comb(n,2)
        raw={m:val(p) for m,p in C.items()}
        if iv is not None:
            raw[3]=0
        tol=2*N*max(error(p) for p in C.values())
        def better(candidate,best):
            if candidate is None:
                return best
            if best is None:
                return candidate
            w,c=candidate
            z,d=best
            if c==d:
                return best
            if abs(w-z)>tol or not tol:
                return candidate if w<z else best
            return candidate if sign(add(corr(c),corr(d),-1))<0 else best

        both=[(0,0),None]
        for L in C:
            p0,b0=N-comb(L,2),comb(n-L,2)
            items=[(m,comb(m,2),comb(m-1,2)) for m in range(3,L+1)
                   if comb(m,2)<=p0 and comb(m-1,2)<=b0]
            @cache
            def dp(j,p,b,need):
                if j<0:
                    return (0,0) if not need else None
                if need>j+1:
                    return None
                m,a,h=items[j]
                lim=min(p//a,b//h)
                ans=dp(j-1,p,b,need)
                if i and m==3:
                    lim=min(lim,1)
                for k in range(1,lim+1):
                    sub=dp(j-1,p-k*a,b-k*h,max(0,need-int(m!=L)))
                    if sub is not None:
                        ans=better((sub[0]+k*raw[m],sub[1]+k*unit[m]),ans)
                return ans
            for z,need in enumerate([0,2]):
                sub=dp(len(items)-1,p0,b0,need)
                if sub is not None:
                    both[z]=better((sub[0]+raw[L],sub[1]+unit[L]),both[z])
            dp.cache_clear()
        for z,proposed,dev in [(0,near,miss),(1,mixed,mixed_miss)]:
            code=both[z][1]
            comparison=sign(add(corr(proposed),corr(code),-1))
            assert comparison>=0
            if comparison:
                dev.append((i,hist(code)))
        p=add(U,corr(both[1][1]))
        vals.append((i,floor_ratio(p),hist(both[1][1]),p[-1]))
    w=min(vals[:-1],key=lambda x:x[1])
    print(n,"all-extremizer exceptions",miss,
          "three-long-size extremizer exceptions",mixed_miss,
          "three-size worst (i, floor1e9, h)",w[:3],
          "three-size minimum leading coefficient",vals[-1][3],flush=True)
    corr.cache_clear()

for n in range(15,25):
    run(n)
```
