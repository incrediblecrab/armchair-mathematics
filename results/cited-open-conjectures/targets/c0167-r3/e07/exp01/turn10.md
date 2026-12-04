```python
# Archive the actual low-range proof, not just its hash. Real splits use the
# RAW interval midpoint, so a preorder needs no cut coordinates. Combined
# with the six closed trees at L>=10 in turn 9 this covers all L<1800.
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
from functools import lru_cache
import base64, zlib

S=65536
def ceil(x): return -( (-x)//1 )
def sqrtq(x,upper=True):
    x=Q(x)
    N=x.numerator<<96
    D=x.denominator
    k=isqrt(N//D)
    return Q(k+int(upper and k*k*D!=N),1<<48)
def dist(a,b):return max(0,a,-b)

@lru_cache(None)
def rho(d,b):
    r=sqrtq(Q(d,b),False)
    return (1+r*r)/(1+r)**2

@lru_cache(None)
def loss(n,m,b):
    v=(1+isqrt(1+8*(m-b)))//2
    v+=v*(v-1)<2*(m-b)
    nonleaf=max(0,b-(n-1-v))
    a,z=sqrtq(b),sqrtq(b-1)
    return (1+nonleaf*(1-sqrtq(Q(1,2)))/(a*z))/(a+z)

def assess(n,m,box):
    ll,hh,tt,uu,d,D=box
    c=Q(2*m,n); k=n-2
    l=max(Q(ll,S),c)
    h=min(Q(hh,S),Q(n-1,2),sqrtq(2*m-n+1))
    if (n-1)<=2*l or h<l:return 'N'
    t=max(Q(tt,S),sqrtq(n-1,False)-1,m/h-1,(l-1)/2)
    T=min(Q(uu,S),h,n//2-1,sqrtq(Q(2*m-n,2)))
    if T<t or (T+1)**2<=n-1 or h*(T+1)<=m:return 'T'
    def cap(v):
        f=k*(2*m*(k+1)-(k+2)*v*v)
        return (sqrtq(f)-v)/(k+1) if f>=0 else -1
    h=min(h,cap(t));T=min(T,cap(l))
    if l>h or t>T or h*(T+1)<=m:return 'E'
    j=(l+t)/k;J=(h+T)/k
    E=2*m-l*l-t*t-(l+t)**2/k
    if E<0:return 'E'
    K=J+sqrtq(E*(k-1)/k)
    W=(c+1-Q(n,2))**2+dist(n-c-2-T,n-c-2-t)**2/Q(k)
    V=min((Q(n*n,4)-W-(t+1)**2)/2,(h-c)*(c+K),h*h-c*c)
    if V<0:return 'V'
    sq=(n*(V+c*c))//1
    V=Q(sq-sq%2,n)-c*c
    if V<0:return 'V'
    rad=sqrtq((n-1)*V)
    B=min(n-1,(h*K)//1,(c+rad)//1,m-ceil(t*(t+1)/2))
    if B<1:return 'B'
    d=max(d,(t*t/(4*B))//1+1,ceil(c-rad))
    if h<n-1:D=min(D,(2*m-l*l-l)//(n-1-h))
    if d>D:return 'G'
    B=min(B,2*m-(n-1)*d)
    if B<max(l,d,c):return 'G'
    alpha=min(1,(K+D-1+D/t)/(K+t))
    if 4*D*B*alpha*alpha<=t*t:return 'P'
    if D==1 and t>1:
        if all(t*loss(n,m,b)>=min(alpha,(b-1)/((b-1)+(t-1/t)**2))
               for b in range(2,B+1)):return 'F'
    V=min(V,(B-c)*(c-d))
    if V<0:return 'G'
    r=rho(d,B)
    if n*(c*c+(1-r)*V)>=2*(T+1)*(c*c+V):return 'R'
    if n*n*r<=4*c*c:return 'D'
    if 2*max(0,n*sqrtq(r)/2-c)**2<=W:return 'C'
    norm=min((T+J)**2*(h-t)**2+(h+K)**2*E,
             (h+K)**2*(2*m-2*l*t-(l+t)**2/k))
    # For every degree distribution with mean c, its expected row norm is
    # at least the minimum over two-point distributions with that mean.
    # This version enumerates the pairs instead of constructing a hull.
    f={z:z*max(0,l+1-J-z)**2+dist(z-J*h,z-j*l)**2 for z in range(d,B+1)}
    if all(n*((y-c)*f[x]+(c-x)*f[y])>norm*(y-x)
           for x in range(d,c//1+1) for y in range(ceil(c),B+1) if x<y
           ) and (c.denominator!=1 or n*f[int(c)]>norm):return 'A'
    return l,h,t,T,d,D

def halves(box,ax):
    a,b=box[ax:ax+2]
    m=(a+b)//2
    assert a<=m<b and (ax==4 or a<m)
    return [box[:ax]+v+box[ax+2:] for v in ((a,m),(m+int(ax==4),b))]

def band(low,high,nmin):
    maxm=(high*(high+S)-1)//(S*S)
    roots=[(n,m) for n in range(nmin,maxm+1) if (n-1)*S>2*low
           for m in range(n,min(maxm,n*(n-1)//2,high*n//(2*S))+1)]
    buf=bytearray();holes=[]
    def visit(n,m,box,depth):
        ans=assess(n,m,box)
        if isinstance(ans,str):buf.extend(ans.encode());return
        l,h,t,T,d,D=ans
        # The effective bounds only choose an axis; neither child inherits
        # them. The canonical decoder splits the raw parent exactly in half.
        candidates=[]
        for ax,x,y in [(0,l,h),(2,t,T),(4,d,D)]:
            a,b=box[ax:ax+2]
            if b-a<(1 if ax==4 else 2):continue
            mid=(a+b)//2
            scale=1 if ax==4 else S
            width=(y-x)*scale
            # First separate values spanning a feasible interval. If the
            # midpoint misses it, reward contracting a wide raw interval.
            score=(width if x*scale<=mid<=y*scale else width/4)+(b-a)/Q(128)
            if ax==4:score*=S
            candidates.append((score,ax))
        if not candidates or depth==55:
            buf.append(ord('?'));holes.append((n,m,*box));return
        ax=max(candidates)[1]
        buf.extend({0:b'l',2:b't',4:b'd'}[ax])
        for child in halves(box,ax):visit(n,m,child,depth+1)
    for n,m in roots:visit(n,m,(low,high,0,high,1,2*m//n),0)
    encoded=base64.b64encode(zlib.compress(bytes(buf),9)).decode()
    # Read back the published serialization. Children are reconstructed
    # separately from halves(), including the integer-vs-real boundary rule.
    it=iter(zlib.decompress(base64.b64decode(encoded)).decode())
    counts=Counter();open2=[]
    def replay(n,m,box):
        tag=next(it)
        if tag in 'ltd':
            i=2*'ltd'.index(tag)
            x,y=box[i:i+2];q=(x+y)//2
            left=list(box);right=list(box)
            left[i+1]=q;right[i]=q+(tag=='d')
            assert left[i]==x and right[i+1]==y
            assert left[i+1]+int(tag=='d')==right[i]
            replay(n,m,tuple(left));replay(n,m,tuple(right))
        elif tag=='?':open2.append((n,m,*box))
        else:
            assert assess(n,m,box)==tag
            counts[tag]+=1
    for n,m in roots:replay(n,m,(low,high,0,high,1,2*m//n))
    assert next(it,None) is None and open2==holes
    print("band /65536",low,high,"roots",len(roots),"leaves",dict(counts),
          "open",len(holes),"complete forest",encoded,flush=True)
    if holes:print("open boxes (n,m,L0,L1,t0,t1,delta0,delta1):",holes,flush=True)
    return len(roots),sum(counts.values()),len(holes)

bs=[(S,57*S//16,11),(57*S//16,4*S,3)]+[(k*S,(k+1)*S,3) for k in range(4,10)]
r=[band(*v) for v in bs]
print("Archived low forest: roots, rejecting leaves, open boxes",tuple(map(sum,zip(*r))))
```
