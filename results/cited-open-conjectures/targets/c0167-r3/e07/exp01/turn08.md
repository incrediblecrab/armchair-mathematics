```python
# Independent low-range audit. Unlike turn 6, each split covers the entire
# incoming box: no inferred contraction is inherited by either child. Use
# exact Fractions for the degree, compression, deletion and row inequalities.
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
from functools import lru_cache
import struct, hashlib, zlib, base64

S = 1 << 16
P = 1 << 32
def ceildiv(x,y): return -((-x)//y)
def isu(x):
    k=isqrt(x)
    return k+(k*k<x)
def root(x,upper=True):
    x=Q(x)
    v=x.numerator*P*P; w=x.denominator
    k=isqrt(v//w)
    return Q(k+(upper and k*k*w!=v),P)
def distance(x,y):
    return max(0,x,-y)  # distance from zero to [x,y]

@lru_cache(None)
def rho_upper(d,b):
    r=root(Q(d,b),False)
    return (1+r*r)/(1+r)**2

@lru_cache(None)
def leaf_loss(n,m,u):
    # At most n-1-vmin neighbors of the parent can be leaves.
    a=m-u
    vmin=(1+isqrt(1+8*a))//2
    vmin+=vmin*(vmin-1)<2*a
    count=max(0,u-(n-1-vmin))
    ru,rv=root(u),root(u-1)
    return (1+count*(1-root(Q(1,2)))/(ru*rv))/(ru+rv)

def screen(n,m,box):
    ll,hh,tt,uu,d,D=box
    k=n-2
    h=min(hh,(n-1)*S//2,isu((2*m-n+1)*S*S))
    l=max(ll,2*m*S//n)
    if l>h or (n-1)*S<=2*l:return 'N'
    t=max(tt,isqrt((n-1)*S*S)-S,m*S*S//h-S,(l-S)//2)
    T=min(uu,h,(n//2-1)*S,isu((2*m-n)*S*S//2))
    if T<t or h*(T+S)<=m*S*S or (T+S)**2<=(n-1)*S*S:return 'T'
    # Cauchy on the n-2 tail, solved as a quadratic, in both directions.
    def rhs(v):
        return k*(2*m*(k+1)*S*S-(k+2)*v*v)
    if min(rhs(l),rhs(t))<0:return 'E'
    h=min(h,ceildiv(isu(rhs(t))-t,k+1))
    T=min(T,ceildiv(isu(rhs(l))-l,k+1))
    if l>h or t>T or h*(T+S)<=m*S*S:return 'E'
    effective=(l,h,t,T)
    l,h,t,T=(Q(x,S) for x in effective)
    c=Q(2*m,n)
    E=2*m-l*l-t*t-(l+t)**2/k
    if E<0:return 'E'
    J=(h+T)/k
    K=J+root(E*(k-1)/k)
    W=(c+1-Q(n,2))**2+distance(n-c-2-T,n-c-2-t)**2/Q(k)
    V=min((Q(n*n,4)-W-(t+1)**2)/2,h*h-c*c,(h-c)*(c+K))
    if V<0:return 'V'
    sq=int(n*(V+c*c))
    V=min(V,Q(sq-sq%2,n)-c*c)
    if V<0:return 'V'
    rad=root((n-1)*V)
    B=min(n-1,int(h*K),int(c+rad),m-ceildiv((t*(t+1)).numerator,2*(t*(t+1)).denominator))
    if B<1:return 'B'
    d=max(d,int(t*t/(4*B))+1,-int((-(c-rad))//1))
    if h<n-1:D=min(D,int((2*m-l*l-l)//(n-1-h)))
    if d>D:return 'G'
    B=min(B,2*m-(n-1)*d)
    if B<d or B<l:return 'G'
    # Projected rank-one perturbation. Using min(1,...) is necessary if
    # the upper bound on <w,Hw> exceeds the lower endpoint t.
    a=min(1,(K+D-1+D/t)/(K+t))
    if 4*D*B*a*a<=t*t:return 'P'
    if D==1 and t>1:
        for u in range(2,B+1):
            cantelli=(u-1)/((u-1)+(t-1/t)**2)
            if t*leaf_loss(n,m,u)<min(a,cantelli):break
        else:return 'F'
    V=min(V,(B-c)*(c-d))
    if V<0:return 'G'
    rho=rho_upper(d,B)
    if n*(c*c+(1-rho)*V)>=2*(T+1)*(c*c+V):return 'R'
    if n*n*rho<=4*c*c:return 'D'
    if 2*max(0,n*root(rho)/2-c)**2<=W:return 'C'

    # Independent row implementation: no affine minorant from turn 6.
    # Minimize a sum of row lower bounds over all real degree frequencies
    # on the integer support [d,B], with mass 1 and prescribed mean c.
    # This is the lower convex envelope of the tabulated ordinates.
    j=(l+t)/k
    norm=min((T+J)**2*(h-t)**2+(h+K)**2*E,
             (h+K)**2*(2*m-2*l*t-(l+t)**2/k))
    if c<d or c>B:return 'G'
    hull=[]
    for z in range(d,B+1):
        f=z*max(0,l+1-J-z)**2+distance(z-J*h,z-j*l)**2
        while len(hull)>=2:
            x,y=hull[-2]; X,Y=hull[-1]
            if (Y-y)*(z-X)<(f-Y)*(X-x):break
            hull.pop()
        hull.append((z,f))
    for ix,(x,y) in enumerate(hull):
        if x>=c:
            if x==c:val=y
            else:
                X,Y=hull[ix-1]
                val=(Y*(x-c)+y*(c-X))/(x-X)
            # Use explicit Fraction above even if all ordinates are ints.
            assert not isinstance(val,float)
            if n*val>norm:return 'A'
            break
    return (*effective,d,D)

def audit_band(lo,hi,nmin):
    forest=bytearray(); holes=[]; counts=Counter()
    maxm=(hi*(hi+S)-1)//(S*S)
    roots=[(n,m) for n in range(nmin,maxm+1) if (n-1)*S>2*lo
           for m in range(n,min(maxm,n*(n-1)//2,hi*n//(2*S))+1)]
    def build(n,m,raw,depth):
        ans=screen(n,m,raw)
        if isinstance(ans,str):
            counts[ans]+=1;forest.extend(ans.encode());return
        l,h,t,T,d,D=ans
        if d<D and (depth>=2 or (h-l<2 and T-t<2)):ax=4
        elif h-l>=max(2,T-t):ax=0
        elif T-t>=2:ax=2
        elif d<D:ax=4
        else:ax=-1
        if ax<0 or depth>=25:
            forest.append(ord('?'));holes.append((n,m,*raw));return
        cut=(ans[ax]+ans[ax+1])//2
        forest.extend(struct.pack('<BI',ax,cut))
        left=list(raw);right=list(raw)
        left[ax+1]=cut;right[ax]=cut+(ax==4)
        build(n,m,tuple(left),depth+1);build(n,m,tuple(right),depth+1)
    for n,m in roots:build(n,m,(lo,hi,0,hi,1,2*m//n),0)

    # Reconstruct the uncontracted partition from the emitted bytes alone.
    # Every signed/weak inequality is evaluated over a *closed* real box;
    # strict inequality is used for row-norm overflow, weak for the lower
    # bound on R. Only integer degree splits omit the space between k,k+1.
    pos=0; replayed=Counter(); missing=[]
    def replay(n,m,raw):
        nonlocal pos
        token=forest[pos];pos+=1
        if token not in (0,2,4):
            reason=chr(token)
            if reason=='?':missing.append((n,m,*raw))
            else:
                assert reason==screen(n,m,raw)
                replayed[reason]+=1
            return
        cut,=struct.unpack_from('<I',forest,pos);pos+=4
        a,b=raw[token:token+2]
        assert a<=cut<b and (token==4 or a<cut)
        pieces=((a,cut),(cut+int(token==4),b))
        for piece in pieces:replay(n,m,raw[:token]+piece+raw[token+2:])
    for n,m in roots:replay(n,m,(lo,hi,0,hi,1,2*m//n))
    assert pos==len(forest) and counts==replayed and missing==holes
    print("band",lo,hi,"/65536:",len(roots),"roots",dict(counts),
          "open",len(holes),"proof SHA256",hashlib.sha256(forest).hexdigest(),flush=True)
    if holes:
        print("all open raw boxes, zlib/base64 of little-endian 8 uint32 per box:",
              base64.b64encode(zlib.compress(b''.join(struct.pack('<8I',*v) for v in holes),9)).decode(),
              flush=True)
    return len(roots),sum(counts.values()),len(holes)

# Split the independent rational audit into batches to respect the time limit.
bands=[(S,57*S//16,11),(57*S//16,4*S,3)]+[(k*S,(k+1)*S,3) for k in range(4,14)]
results=[audit_band(*b) for b in bands]
print("Independent exact audit through L=14: roots/rejecting leaves/open boxes",
      tuple(map(sum,zip(*results))))
```
