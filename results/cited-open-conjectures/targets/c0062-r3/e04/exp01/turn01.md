```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="mac_slope_", dir="."))
engine = r'''
from functools import cache
from itertools import product, accumulate
from collections import Counter
from math import factorial
from pathlib import Path
import pickle, time

@cache
def parts(n, cap):
    if not n:
        return ((),)
    return tuple((v,)+p for v in range(min(n,cap),0,-1) for p in parts(n-v,v))

@cache
def dom(l,m):
    return sum(l)==sum(m) and all(a>=b for a,b in zip(accumulate(l+(0,)*len(m)),accumulate(m)))

def deg(l):
    return sum(v*(v-1)//2 for v in l)

@cache
def cols(l):
    return tuple(sum(v>j for v in l) for j in range(max(l,default=0)))

@cache
def prev(l,r):
    return tuple(tuple(i for i in v if i) for v in product(*(range(b,a+1) for a,b in zip(l,l[1:]+(0,)))) if sum(v)==sum(l)-r)

@cache
def factors(l,v):
    # Horizontal-strip branching psi: product b_v(s)/b_l(s) over R\C.
    a,b=cols(l),cols(v)
    cnt=Counter()
    for i,small in enumerate(v):
        if small==l[i]:
            continue
        for j in range(small):
            if a[j]!=b[j]:
                continue
            av,al=small-j-1,l[i]-j-1
            leg=a[j]-i-1
            cnt[av,leg+1]+=1
            cnt[al+1,leg]+=1
            cnt[av+1,leg]-=1
            cnt[al,leg+1]-=1
    return tuple(sorted((i,j,e) for (i,j),e in cnt.items() if e))

@cache
def branch(l,m):
    return tuple((v,factors(l,v)) for v in prev(l,m[-1]) if dom(v,m[:-1]))

def evaluator(q,t,mod):
    mask=mod-1
    @cache
    def fact(a,b):
        return (1-pow(q,a,mod)*pow(t,b,mod))&mask
    @cache
    def power(a,b,e):
        f=fact(a,b)
        assert e>0 or f%2
        return pow(f,e,mod)
    @cache
    def weight(fs):
        y=1
        for a,b,e in fs:
            y=(y*power(a,b,e))&mask
        return y
    @cache
    def mono(l,m):
        if l==m:
            return 1
        return sum(weight(fs)*mono(v,m[:-1]) for v,fs in branch(l,m))&mask
    def hook(l):
        y=1
        for i,v in enumerate(l):
            for j in range(v):
                y=y*fact(v-j-1,cols(l)[j]-i)&mask
        return y
    return mono,hook

def run(n, only=None, dest=None):
    start=time.monotonic()
    P=parts(n,n)
    rows={l:[m for m in P if dom(l,m) and (only is None or dom(m,only[1]))]
          for l in P if len(l)>1 and (only is None or l==only[0])}
    D=max(map(deg,rows))
    # Coefficient bound for F(q,1-u):
    # ||F(q,t)||_1 <= (n!)^2 2^n by modified Macdonald Schur positivity,
    # Young's rule and |chi^nu(rho)|<=f^nu in the power-sum expansion
    # of s_nu[(1-t)X].  deg_t F <= n(lambda)+n+n(mu).
    s=2*factorial(n).bit_length()+2*n+n*(n-1)+4
    B=1<<s
    bits=n*s
    low=(1<<bits)-1
    mod=1<<(bits+2*D+2)
    mask=mod-1
    t=1-B
    HL,_=evaluator(0,t,mod)
    elimination={}
    for l,ms in rows.items():
        elimination[l]=[[(i,h) for i,v in enumerate(ms[:j]) if dom(v,m) and (h:=HL(v,m))]
                        for j,m in enumerate(ms)]
    def values(q,ls):
        mono,hook=evaluator(q,t,mod)
        out={}
        for l in ls:
            c=hook(l)
            v=[]
            for m,terms in zip(rows[l],elimination[l]):
                v.append((c*mono(l,m)-sum(v[i]*h for i,h in terms))&mask)
            out[l]=v
        mono.cache_clear()
        return out
    data={l:[] for l in rows}
    for r in range(D+1):
        for l,v in values(2*r,[l for l in rows if r<=deg(l)]).items():
            data[l].append(v)
    check=values(2*(D+1),rows)
    # Newton interpolation at 0,2,4,... .  Exact division of differences
    # by 2^i i! loses at most 2D bits of 2-adic precision, once, not per step.
    div=[]
    for i in range(D+1):
        den=(1<<i)*factorial(i)
        tw=(den&-den).bit_length()-1
        odd=den>>tw
        M=mod>>tw
        div.append((tw,odd,M,(-pow(M,-1,odd))%odd if odd>1 else 0))
    jets={}
    for l,matrix in data.items():
        for j,(m,samples) in enumerate(zip(rows[l],zip(*matrix))):
            if only and m!=only[1]:
                continue
            w=list(samples)
            cs=[]
            for i in range(len(samples)):
                tw,odd,M,inv=div[i]
                assert w[0]% (1<<tw)==0
                x=w[0]>>tw
                cs.append(((x+M*((x*inv)%odd))//odd)&low)
                w=[(b-a)&mask for a,b in zip(w,w[1:])]
            h=[cs[-1]]
            for i in range(len(cs)-2,-1,-1):
                h=[(cs[i]-2*i*h[0])&low]+[(a-2*i*b)&low for a,b in zip(h,h[1:])]+[h[-1]]
            assert sum(v*(2*(D+1))**a for a,v in enumerate(h))&low==check[l][j]&low
            ans=[]
            for z in h:
                col=[]
                for _ in range(n):
                    v=z&(B-1)
                    if v>=B//2: v-=B
                    col.append(v)
                    z=(z-v)>>s
                ans.append(tuple(col))
            assert all(sum(c)==0 for c in zip(*ans)), (l,m,'q=1')
            assert l==m or not any(ans[0]), (l,m,'q=0')
            jets[l,m]=tuple(ans)
    if dest:
        Path(dest).write_bytes(pickle.dumps(jets))
    print("jets",n,"pairs",len(jets),"max_q_degree",D,"seconds",round(time.monotonic()-start,2),flush=True)
    return jets
'''
(work/"engine.py").write_text(engine)
print("workspace",str(work),flush=True)
exec(engine)
toy=run(3)
assert toy[((2,1),(2,1))]==((0,0,1),(0,0,-1))
assert not any(map(any,toy[((2,1),(1,1,1))]))
run(10,dest=work/"10.pkl")
```
