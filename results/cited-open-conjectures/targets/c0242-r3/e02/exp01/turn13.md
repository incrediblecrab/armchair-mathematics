```python
from math import gcd, isqrt
from collections import Counter
from time import monotonic

ns=[8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
    8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
    8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]

# The integer span of the remaining two difference-moment columns is
# A*<(1,b),(0,c)>. Membership tests all primes and prime powers at once.
# index[k] is the additive order of column k modulo the columns AFTER k.
# If it is >1 (or infinite), a first nonzero D at k is impossible.
def suffix(n):
    m=(n-1)//2
    j=(n+1)%2
    W=[]
    w=1
    for k in range(m+1):
        x=2*k-n
        W.append((w*(x if j else 1),x*x))
        w=-w*(n-k)//(k+1)
    H=[None]*(m+2)
    I=[None]*(m+1)
    H[m+1]=(0,0,0)
    for k in reversed(range(m+1)):
        w,q=W[k]
        A,b,c=H[k+1]
        if not A:
            H[k]=(abs(w),q,0)
            continue
        a=gcd(A,w)
        t,u=A//a,w//a
        e=gcd(c,u*(q-b))
        d=t*e
        s=pow(u,-1,t) if t!=1 else 0
        B=b+s*u*(q-b)
        H[k]=(a,B%d if d else B,d)
        if c:
            I[k]=t*(c//e)
            assert I[k]*a*a*d==A*A*c
    return H,I,W

def mem(H,x,y):
    a,b,c=H
    if not a:return x==y==0
    return x%a==0 and ((y-b*x)%(a*c)==0 if c else y==b*x)

# Stronger than checking single-coordinate orders: for a small interval
# check whether any ternary assignment with its first digit +1 has its
# exact pair of integer moments in the entire remaining suffix lattice.
# Integer combinations at later coordinates are a relaxation of ternary.
def local(H,W,a,end):
    A,b,c=H[end+1]
    if not A or not c:
        return None
    d=H[a][0]
    mod1=A//d
    mod2=mod1*c
    cols=[(w//d,(w//d)*(q-b)) for w,q in W[a:end+1]]
    g=gcd(mod2,*(v for u,v in cols))
    mod2//=g
    cols=[(u%mod1,v//g%mod2) for u,v in cols]
    # The first factor can also be reduced when the test window does not
    # generate every first-coordinate residue.
    def gen(C):
        s={(0,0)}
        for u,v in C:
            s=s|{((x+u)%mod1,(y+v)%mod2) for x,y in s}|{
                ((x-u)%mod1,(y-v)%mod2) for x,y in s}
        return s
    u,v=cols[0]
    t=len(cols)//2
    L=gen(cols[1:t+1])
    R=gen(cols[t+1:])
    return any(((-x-u)%mod1,(-y-v)%mod2) in R for x,y in L)

clock=monotonic()
for n in ns:
    H,I,W=suffix(n)
    for k in range(0,len(I),37):
        w,q=W[k]
        assert mem(H[k],w,w*q)
        assert (I[k]==1)==mem(H[k+1],w,w*q)
    anchors=[k for k,i in enumerate(I) if i!=1]
    starts=[0]+[k+1 for k in anchors[:-1]]
    gaps=[k-a+1 for k,a in zip(anchors,starts)]
    # For every k where single-column membership was inconclusive,
    # select the highest-density suffix congruence within 15 coordinates.
    exc=len(anchors)
    unknown=[]
    for a,i in enumerate(I):
        if i!=1:continue
        end=min(len(W)-3,a+14)
        opts=[h for h in range(a+1,end+1) if I[h]!=1 and I[h] is not None]
        if opts:
            def score(h):
                A,b,c=H[h+1];aa,bb,cc=H[a]
                return ((A//aa)**2*c//cc,3**(h-a))
            best=opts[0]
            for h in opts[1:]:
                v,t=score(h);u,s=score(best)
                if v*s>u*t:best=h
            if local(H,W,a,best) is False:
                exc+=1
                continue
        unknown.append(a)
    print(n,"integer-lattice first-D excluded",exc,"unresolved",len(unknown),
          "direct orders",len(anchors),"longest gap",max(gaps),
          "gaps >20",sum(g>20 for g in gaps),"largest finite order",
          max(i for i in I if i is not None),"seconds",round(monotonic()-clock,1),flush=True)
    if n==ns[0]:
        print("first orders (k,index)",[(k,I[k]) for k in anchors[:50]],
              "hard gaps",[(a,k) for a,k,g in zip(starts,anchors,gaps) if g>23],flush=True)
```
