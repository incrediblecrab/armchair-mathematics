```python
from math import comb
from functools import lru_cache, cache
from collections import Counter
from fractions import Fraction
import numpy as np

# Connected laminar family containing the rank-20 conflicting flags:
# N = T_5(U_{1,1} + 3 U_{1,2} + U_{a,n} + U_{b,s}).
# Both n and s vary independently with NO upper bound. In the dual
# rank formula, k=a+b-1, and rank(v)=|v|-max(0,delta-k), where
# delta=sum_i max(0,v_i-u_i), u_i=size_i-capacity_i.
def sweep(r, caps):
    R=r-1
    B=320
    base=1<<B
    assert (1<<(2*r))*(3*r+20)**r < base//2
    @cache
    def choose(n,j):
        return comb(n,j) if 0<=j<=n else 0
    def top(S,p):
        out=[]
        for j in range(R-p+1):
            if p==j==0:
                out.append(1)
                continue
            v=0
            for l in range(j+1):
                w=0
                for i,row in enumerate(S):
                    g=p+j-i-l
                    a=row[l]
                    y=(a<<(B*(g+1)))-a
                    w+=y if g%2 else -y
                if l<j:
                    a=out[l]; g=j-l
                    y=(a<<(B*(g+1)))-a
                    w+=y if g%2 else -y
                v+=choose(j,l)*w
            val,rem=divmod(v,base-1)
            assert rem==0
            out.append(val)
        return tuple(out)
    boole=top([],0)
    def gamma(p):
        c=[]
        for _ in range(r):
            y=p%base
            if y>base//2: y-=base
            p=(p-y)//base
            c.append(y)
        assert not p and c==c[::-1]
        g=[]
        for i in range(R//2+1):
            g.append(c[i]-sum(v*choose(R-2*j,i-j) for j,v in enumerate(g)))
        return g
    allpolys=[]
    for a,b in caps:
        k=a+b-1
        def rk(X):
            return sum(u for u,c in X)+min(k,sum(c for u,c in X))
        @lru_cache(maxsize=256)
        def types(X,limit):
            # Below the elongation threshold every subset is a Boolean
            # flat. At or above it every saturated class must be full.
            A={(0,0):1}
            for u,c in X:
                n=u+c
                D=Counter()
                for (e,j),v in A.items():
                    for l in range(min(n,limit-j,u+k-1-e)+1):
                        D[e+max(0,l-u),j+l]+=v*choose(n,l)
                A=D
            H=Counter()
            for (_,j),v in A.items():
                H[(),j]+=v
            for mask in range(1<<len(X)):
                Y=tuple(t for i,t in enumerate(X) if mask>>i&1)
                deficit=sum(c for u,c in Y)
                if deficit<k: continue
                rank=rk(Y)
                if rank>limit: continue
                coeff=[1]
                for i,(u,c) in enumerate(X):
                    if mask>>i&1: continue
                    if not u:
                        coeff=[]
                        break
                    d=[0]*(min(limit-rank,len(coeff)-1+u-1)+1)
                    for j,v in enumerate(coeff):
                        for l in range(min(u,len(d)-j)):
                            d[j+l]+=v*choose(u+c,l)
                    coeff=d
                for j,v in enumerate(coeff):
                    if deficit==k: H[(),rank+j]+=v
                    else: H[Y,j]+=v
            return tuple((Y,j,v) for (Y,j),v in H.items())
        @lru_cache(maxsize=1800)
        def aug(X):
            p=rk(X)
            assert p<=R
            if not X: return boole
            if sum(c for u,c in X)<=k: return boole[p:]
            # S[i][l] sums F* over proper rank-i flats, with l extra
            # Boolean factors in the bottom interval. D^{-1} determines top.
            S=[[0]*(R-i+1) for i in range(p)]
            for Y,j,v in types(X,p-1):
                i=rk(Y)+j
                vals=aug(Y)
                for l in range(R-i+1):
                    S[i][l]+=v*vals[j+l]
            return top(S,p)
        @lru_cache(maxsize=2048)
        def atom(Y,j):
            g=r-rk(Y)-j
            v=aug(Y)[j]
            y=(v<<(B*g))-v
            return y if g%2 else -y
        def slices(X,jmax):
            # Coefficient of binom(free_size,j) in H*. A class with
            # u>=r is indistinguishable from free elements in proper flats.
            ts=types(tuple(sorted(X)),R)
            out=[]
            for j in range(jmax+1):
                v=sum(mult*atom(Y,l+j) for Y,l,mult in ts if rk(Y)+l+j<=R)
                y,rem=divmod(v,base-1)
                assert rem==0
                out.append(y)
            return out
        def tail(X,t0):
            A=slices(X,R)
            return [gamma(sum(choose(t0,j-l)*A[j] for j in range(l,r))) for l in range(r)]
        core=((0,1),)+((1,1),)*3
        cs=[]
        grid=0
        for n in range(a,r+a):
            for s in range(b,r+b):
                if 7+n+s<r+5: continue
                cs.append(gamma(slices(core+((n-a,a),(s-b,b)),0)[0]))
                grid+=1
        for n in range(a,r+a):
            cs.extend(tail(core+((n-a,a),),r+b))
        for s in range(b,r+b):
            cs.extend(tail(core+((s-b,b),),r+a))
        cs.extend(tail(core,2*r+a+b))
        print("r",r,"capacities",(a,b),"finite size pairs",grid,
              "unbounded chambers",2*r+1,"total gamma tests",len(cs),flush=True)
        allpolys+=cs
        types.cache_clear(); aug.cache_clear(); atom.cache_clear()

    C=np.array(allpolys,float)
    C/=C.max(axis=1)[:,None]
    def roots(c):
        y=np.roots(c[::-1])
        assert max(abs(y.imag))<1e-8 and max(y.real)<0
        return np.sort(-y.real)
    def dyad(a,b):
        A,D=a**.65*b**.35,a**.35*b**.65
        q=1
        while int(A*q)+1>=D*q: q*=2
        return Fraction(int(A*q)+1,q)
    rr=roots(C[0]); lo,hi=rr[:-1].copy(),rr[1:].copy()
    h=len(rr)
    for _ in range(100):
        if any(lo>=hi):
            print("joint coefficient separator obstruction; not a counterexample",flush=True)
            return
        pp=[dyad(a,b) for a,b in zip(lo,hi)]
        ok=True
        for j,p in enumerate(pp,1):
            v=np.array([(-float(p))**i for i in range(h+1)])
            y=(-1)**j*np.einsum('ij,j->i',C,v)
            if min(y)<=0:
                ok=False
                rr=roots(C[np.argmin(y/np.einsum('ij,j->i',C,abs(v)))])
                lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if ok:
            assert all(c[0]>0 and c[-1]>0 for c in allpolys)
            for j,p in enumerate(pp,1):
                v=[(-p.numerator)**i*p.denominator**(h-i) for i in range(h+1)]
                assert all((-1)**j*sum(x*y for x,y in zip(c,v))>0 for c in allpolys)
            print("r",r,"all (n,s) certified, exact separators",",".join(map(str,pp)),flush=True)
            return
    raise ArithmeticError("separator proposal loop")

sweep(20,[(1,1),(1,2),(2,2),(1,3),(2,3)])
```
