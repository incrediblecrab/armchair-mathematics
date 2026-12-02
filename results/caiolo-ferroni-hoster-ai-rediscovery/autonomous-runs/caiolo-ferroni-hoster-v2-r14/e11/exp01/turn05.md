```python
from functools import cache
from fractions import Fraction as F
from math import comb, factorial, lcm
from time import monotonic

# A packing certificate that does not enumerate profiles. At one signed
# separator write V for the uniform value and a_l for the line increment.
# Distribute V + sum a_l among the legs, giving size l the budget l*V/n+a_l.
# Distribute each leg's budget equally over the n-l elements outside it.
# A block of total size p can use the fraction (p-l)/(n-l) of this budget.
# Distinct compatible blocks cannot spend the same ordered leg-pair twice.
N=54
W=factorial(N).bit_length()+2*N+8
base=1<<W
@cache
def bn(n): return tuple(comb(n,i) for i in range(n))
def rank(a,b,c): return min(a+b+c,2+b+c,3+c,4)
def unpack(h,n):
    out=[]
    for _ in range(n):
        v=h%base
        if 2*v>=base: v-=base
        out.append(v); h=(h-v)>>W
    assert h==0
    return out
@cache
def T(a,b,c):
    r=rank(a,b,c); q=a+b+c-r
    I=sum(v*T(i,b,c)[0] for i,v in enumerate(bn(a)))
    J=sum(v*T(a,j,c)[1] for j,v in enumerate(bn(b)))
    h=0
    if q and (not a or rank(a-1,b,c)==r) and (not b or rank(a,b-1,c)==r) and (not c or rank(a,b,c-1)==r):
        K=sum(v*T(a,b,k)[2] for k,v in enumerate(bn(c)))
        s=unpack(I+J+K,q+1)
        u=-1; cs=[]
        for j in range(q):
            u+=s[q-j]-s[j]; cs.append(u)
        assert cs==cs[::-1] and (-1)**q*cs[0]>0
        for v in reversed(cs): h=(h<<W)+v
    return h,h+I,h+I+J
@cache
def G(n,l=0,p=0):
    a,b,c=(l,p-l,n-p) if p else (l,0,n-l)
    assert n<=N and rank(a,b,c)==4
    L=n-5; h=unpack((-1)**(n-4)*T(a,b,c)[0],L+1)
    g=[]
    for j in range(L//2+1):
        g.append(h[j]-sum(v*comb(L-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)
def ev(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    a,b=t.as_integer_ratio(); h=g[-1]; v=1
    for w in g[-2::-1]:
        v*=b; h=w*v-a*h
    return h
@cache
def sep(n):
    g=G(n); d=len(g)-1
    if n==15: z=(F(0),F(15,4096),F(7,128),F(9,32),F(2),None)
    else:
        for step in (8,32,128):
            best=[]
            for e in range(-n-6,13):
                scale=F(2)**e
                for k in range(step,2*step):
                    t=scale*k/step; v=ev(g,t)
                    if not v: continue
                    sign=1 if v>0 else -1
                    if not best or best[-1][0]!=sign: best.append((sign,t,0,1))
                    den=ev(g,-t)
                    if abs(v)*best[-1][3]>best[-1][2]*den: best[-1]=(sign,t,abs(v),den)
            if len(best)==d+1: break
        assert len(best)==d+1,(n,len(best),d)
        z=(F(0),*(row[1] for row in best[1:-1]),None)
    assert len(z)==d+1 and all((-1)**j*ev(g,t)>0 for j,t in enumerate(z))
    return z
def signed(n,l=0,p=0):
    g=G(n,l,p)
    return tuple((-1)**j*ev(g,t) for j,t in enumerate(sep(n)))

def run(n):
    V=signed(n)
    lines={l:signed(n,l) for l in range(3,n-2)}
    Q=lcm(*(n-l for l in lines))
    A=n*Q
    rates={l:tuple((v*l+n*(u-v))*(Q//(n-l)) for v,u in zip(V,vs))
           for l,vs in lines.items()}
    negleg=sum(x<=0 for vs in rates.values() for x in vs)
    bad=0; tests=0; worst=None
    for p in range(6,n-2):
        P=signed(n,0,p)
        inc={l:tuple(A*(lp-line-plane+v)+(p-l)*rate
                     for lp,line,plane,v,rate in zip(signed(n,l,p),lines[l],P,V,rates[l]))
             for l in range(3,p-2)}
        for j,v in enumerate(V):
            # With each l<=p-3, every partition of p here has at least two legs.
            f=[0,None,None]+[None]*(p-2)
            prev=[0]*(p+1)
            for u in range(3,p+1):
                for l in range(3,min(u,p-3)+1):
                    if f[u-l] is None: continue
                    h=f[u-l]+inc[l][j]
                    if f[u] is None or h<f[u]:
                        f[u]=h;prev[u]=l
            assert f[p] is not None
            slack=A*(P[j]-v)+f[p]
            tests+=1; bad+=slack<=0
            if worst is None or slack*worst[1]<worst[0]*A*v:
                legs=[]; u=p
                while u:
                    legs.append(prev[u]); u-=prev[u]
                worst=(slack,A*v,(n,j,str(sep(n)[j]),p,tuple(legs)))
    return negleg,bad,tests,worst

start=monotonic()
counts=[0,0,0]; worst=None; firstbad=None
for n in range(12,N+1):
    a,b,c,w=run(n)
    counts=[x+y for x,y in zip(counts,(a,b,c))]
    if worst is None or w[0]*worst[1]<worst[0]*w[1]: worst=w
    if (a or b) and firstbad is None:
        firstbad=(n,a,b,F(w[0],w[1]),w[2]); print("first bound failure",firstbad,flush=True)
    if n%6==0 or n==N:
        print("through",n,"nonpositive leg budgets, failed block bounds, tested block minima",counts,
              "worst slack/V",float(F(worst[0],worst[1])),worst[2],
              "elapsed",round(monotonic()-start,1),flush=True)
print("exact worst",F(worst[0],worst[1]),worst[2])
print("models",G.cache_info(),"occupancies",T.cache_info())
```
