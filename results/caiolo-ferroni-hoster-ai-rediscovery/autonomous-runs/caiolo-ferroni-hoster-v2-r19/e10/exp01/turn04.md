```python
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial
from time import monotonic
import numpy as np

def gamma(h):
    h = list(h)
    assert h == h[::-1]
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        a = h[i]
        g.append(a)
        for j in range(d-2*i+1):
            h[i+j] -= a*comb(d-2*i,j)
    assert not any(h)
    return g

def rootforms(n):
    r = n-4
    D = (r-1)//2
    h = [1]
    for s in range(2,r):
        h = [(j+1)*u+(s-j)*v for j,(u,v) in enumerate(zip(h+[0],[0]+h))]
    g = gamma(h)
    def ev(t):
        a,b = t.as_integer_ratio()
        k = b.bit_length()-1
        z = g[-1]
        for j in range(1,len(g)):
            z = (g[-1-j] << (k*j)) - a*z
        return z

    intervals = []
    old,q0 = g[0],Fraction(0)
    for k in range(-n-6,2*n.bit_length()+2):
        for j in range(16,32):
            q = Fraction(j,16)*Fraction(2)**k
            u = ev(q)
            if not u:
                intervals.append((q,q))
            elif old*u<0:
                a,b = q0,q
                for it in range(n+10):
                    mid = (a+b)/2
                    f = ev(mid)
                    if not f:
                        a=b=mid
                        break
                    if f*old>0:
                        a=mid
                    else:
                        b=mid
                intervals.append((a,b))
            old,q0 = u,q
    assert len(intervals)==len(g)-1 and len(intervals) in (D-1,D)
    forms = []
    for i,(a,b) in enumerate(intervals,1):
        q = max(a.denominator,b.denominator)
        v,w = int(a*q),int(b*q)
        weights = [q**(D-j)*(v**j if (i+j)%2==0 else -w**j)
                   for j in range(D+1)]
        norm = max(map(abs,weights))
        scale = 1 << (factorial(n).bit_length()+2*n+20)
        forms.append([t*scale//norm for t in weights])
    return forms

def flagweights(n):
    # n! times the linear contribution of a single size-(k,l)
    # line-plane flag of N to Gamma_{N*}.
    r = n-4
    fac = [factorial(t) for t in range(n+1)]
    C = [[comb(t,s) for s in range(t+1)] for t in range(n+1)]
    W = 3*n+2*fac[n].bit_length()+5
    B = 1<<W
    mask = B-1
    @lru_cache(None)
    def F(t,word,last=False):
        j = word.bit_count()
        if not j:
            return 0
        v = 1-(1<<(W*(j+(not last))))
        for s in range(1,t):
            tail = word>>s
            if not tail:
                break
            pref = word & ((1<<s)-1)
            if not pref:
                continue
            ell = (tail & -tail).bit_length()-1
            j = tail.bit_count()
            a = C[t][s]*C[t-s-1][ell]*F(s,pref)
            if ell&1:
                a = -a
            v += a-(a<<(W*(j+(not last))))
        return v//(B-1)

    full=(1<<n)-1
    wt = {(i,j):(-1)**r*F(n,full^((1<<(n-1))|(1<<(n-2))|
                                   (1<<(n-i))|(1<<(n-j))),True)
          for i in range(3,n) for j in range(i+1,n+1)}
    F.cache_clear()
    inner = {(i,l):sum(fac[l-i]//fac[l-j+1]*fac[n-j]*wt[i,j]
                        for j in range(i+1,l+2))
             for l in range(3,n) for i in range(3,l+1)}
    ans = {}
    for l in range(3,n):
        for k in range(2,l):
            h = (l-k)*(n-l)*sum(fac[k]//fac[k-i+1]*inner[i,l]
                                  for i in range(3,k+2))
            coeff = []
            for _ in range(r):
                u = h&mask
                if u>=B//2:
                    u-=B
                coeff.append(u)
                h=(h-u)>>W
            assert h==0
            ans[k,l] = gamma(coeff)
    return ans

def test(n):
    start=monotonic()
    forms=rootforms(n)
    flags=flagweights(n)
    D=(n-5)//2
    assert all(len(g)==D+1 for g in flags.values())
    # Since each actual flag has positive multiplicity, downward rounding
    # per flag remains a rigorous lower bound. Keep all vectorized sums
    # within int64 (there are fewer than n^3 line-plane flags).
    cap=(1<<57)//n**3
    W=np.zeros((n+1,n+1,len(forms)),dtype=np.int64)
    for j,f in enumerate(forms):
        row={key:sum(a*b for a,b in zip(f,g)) for key,g in flags.items()}
        mx=max(map(abs,row.values()))
        for (k,l),v in row.items():
            W[k,l,j]=v*cap//mx

    # Credit each flag to the support of the first point on its line.
    # A same-edge line goes wholly to that edge; a line joining two
    # different supports is ordinary, and each support gets half.
    # Store twice this credit to avoid denominators.
    w3=W[2,3]
    side=np.zeros_like(W)
    for k in range(n-1):
        b=np.arange(n-k+1,dtype=np.int64)
        side[k,:n-k+1]=2*W[k,k+b]+(k*b[:,None])*(
            W[2,k+b]+(n-k-b[:,None])*w3)
    credit={}
    bias={}
    for k in range(n-1):
        for o in range(min(n-k,n-2)+1):
            s=n-k-o
            lo=int(o==0 and k!=0)
            b=np.arange(lo,s//2+1)
            bias[k,o]=2*o*W[k,k+1]+k*o*(W[2,k+1]+W[2,o+1]+s*w3)
            credit[k,o]=bias[k,o]+(side[k,b]+side[k,s-b]).min(axis=0)

    # Relax consistency of the side splits; subsequently also relax the
    # two edge multiplicities within each opposite-pair total separately.
    pair={t:np.min([credit[k,t-k]+credit[t-k,k]
                    for k in range(max(0,t-n+2),t//2+1)],axis=0)
          for t in range(n+1)}
    bad=[]
    for t in range((n+2)//3,n+1):
        for u in range((n-t+1)//2,min(t,n-t)+1):
            v=n-t-u
            lb=pair[t]+pair[u]+pair[v]
            if np.any(lb<=0):
                bad.append((t,u,v,lb<=0))

    # Restore the actual six multiplicities only in the residual boxes.
    # The canonical orientation of the first two opposite pairs can be
    # fixed by an even number of pair flips; try both orders on the third.
    residual=checked=0
    missed=set()
    first=None
    for t,u,v,jj in bad:
        for a in range((t+1)//2,min(t,n-2)+1):
            f=t-a
            la=credit[a,f]+credit[f,a]
            for b in range((u+1)//2,min(u,n-2)+1):
                e=u-b
                lab=la+credit[b,e]+credit[e,b]
                if np.all((lab+pair[v])[jj]>0):
                    continue
                residual+=1
                cs=np.arange(max(0,v-n+2),min(v,n-2)+1)
                ds=v-cs
                ok=(a+b+cs>0)&(a+ds+e>0)&(b+ds+f>0)&(cs+e+f>0)
                cs,ds=cs[ok],ds[ok]
                if not len(cs):
                    continue
                # For each edge, the adjacent edges split into two groups
                # indexed by which endpoint of its opposite edge they meet.
                score=(bias[a,f]+side[a,b+ds]+side[a,cs+e]
                       +bias[f,a]+side[f,b+cs]+side[f,ds+e]
                       +bias[b,e]+side[b,a+ds]+side[b,cs+f]
                       +bias[e,b]+side[e,a+cs]+side[e,ds+f]
                       +side[cs,a+e]+side[cs,b+f]
                       +side[ds,a+b]+side[ds,e+f]
                       +np.array([bias[int(c),int(d)]+bias[int(d),int(c)]
                                  for c,d in zip(cs,ds)]))
                checked+=len(cs)
                ii,js=np.where(score<=0)
                if len(ii) and first is None:
                    i=int(ii[0])
                    first=(a,b,int(cs[i]),int(ds[i]),e,f)
                missed.update(int(j)+1 for j in js)
    labeled=comb(n+5,5)-4*comb(n+2,2)
    print(n,"profiles",labeled,"opposite-total triples needing refinement",len(bad),
          "residual pair splits",residual,"individually checked orientations",checked,
          "Eulerian sign indices not certified",sorted(missed),"first",first,
          "seconds",round(monotonic()-start,2),flush=True)
    return not missed

start=monotonic()
for n in (16,47,48,49,50,51,52,56,60,64,68,72,76,80,84):
    before=monotonic()
    test(n)
    if monotonic()-start+1.6*(monotonic()-before)>240:
        break
```
