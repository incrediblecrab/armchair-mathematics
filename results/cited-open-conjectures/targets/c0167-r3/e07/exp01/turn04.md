```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import zlib, base64, hashlib

# A stronger row certificate: put s=1+(1-j)/L, z=d/L, and use any
# 0<=e<=min(delta/L,s). For e<=z<=s the difference
# z*(s-z)^2 - e*((s-e/2)^2-(s-3*e/4)*z) = (z-e)*(z-s+e/2)^2.
# For z>=s the affine minorant is nonpositive. Unlike the Jensen bound,
# summing this minorant retains a term linear in the mean degree deficit.
def up(x):
    assert x>=0
    S=1<<32
    k=isqrt((x.numerator*S*S)//x.denominator)
    return Q(k+(k*k*x.denominator<x.numerator*S*S),S)

def reject(box):
    a,A,p,P,u,U=box                       # closed bounds on 1/L,L/n,g/L
    if p*(2+a)>=1: return 'n'              # n>2L+1
    if P*((1-u+A)**2+A*A)<=a: return 'b'  # t+1>sqrt(n-1)
    if P*(1-2*u+2*A+A*A)<=a: return 'h'   # Hong + strict edge bound
    if U>=1: return None
    B=2*A*(1-2*p*(1-U))-8*(p*a)**2        # j=2L/n; tail shifted trace + u_actual^2 < B
    if B<=u*u:return 'T'
    E=B-u*u
    H=1+2*P*A+up(E)
    F=min(H*H*B,(1-u+2*P*A)**2*U*U+H*H*E)
    s=1+(1-2*P)*a
    ell=max(Q(0),s-2*up(F)/(1-U))
    # e=p_actual*(1-u_actual)^2/4; deletion and b<n ensure e<delta/L.
    # After division by e, p_actual/e = 4/(1-u_actual)^2.
    e0=p*(1-U)**2/4
    e1=P*(1-u)**2/4
    assert e1<s
    # Use the same lower s on both sides of the minorant identity.
    ell=max(ell,((s-e1/2)**2-4*F/(1-U)**2)/(s-3*e0/4))
    hi=min(Q(1),2*P*(1-u+A))
    if ell>hi:return 'J'
    r=p*(1-U)/2
    rho=(1+r*r)/(1+r)**2
    if 4*(p*ell)**2>=rho:return 'D'
    # V<= (L-c)*(c-lambda_n), using lambda_n/L >= -2P*A-sqrt(E)
    y=min(1-ell*ell,(1-ell)*(hi+2*P*A+up(E)))
    if ell*ell+y>0 and 1-rho*y/(ell*ell+y)>=2*P*(1-u+A):return 'R'
    # Full trace-compression slack, divided by (n/2)^2.
    W=max(Q(0),1-2*P*(hi+A),2*p*(ell+a)-1)**2
    W+=4*p*a/(1-2*p*a)*max(Q(0),1-P*(hi+2*A+1-u))**2
    if W+4*(p*(1-U+a))**2>1:return 'V'
    if 2*max(Q(0),up(rho)-2*p*ell)**2<=W:return 'C'
    return None

def split(box,k):
    i={'P':2,'U':4}[k]
    mid=(box[i]+box[i+1])/2
    return box[:i+1]+(mid,)+box[i+2:],box[:i]+(mid,)+box[i+1:]

def cover(lo,hi,depth):
    root=(1/Q(hi),1/Q(lo),Q(0),Q(1,2),Q(0),up(2/Q(lo)))
    def build(box,d):
        k=reject(box)
        if k:return k
        if d==depth:return '?'
        k='PU'[d%2]
        l,r=split(box,k)
        return k+build(l,d+1)+build(r,d+1)
    tree=build(root,0)
    # Independent recursive decoding checks that a split partitions exactly
    # the parent interval, including the shared endpoint. Check every leaf.
    stream=iter(tree); holes=[]
    def replay(box):
        k=next(stream)
        if k not in ('P','U'):
            if k=='?':holes.append(box)
            else:assert reject(box)==k
            return
        i=2 if k=='P' else 4
        m=sum(box[i:i+2])/2
        l=list(box);r=list(box)
        l[i+1]=r[i]=m
        assert box[i]<m<box[i+1]
        assert split(box,k)==(tuple(l),tuple(r))
        replay(tuple(l));replay(tuple(r))
    replay(root)
    assert next(stream,None) is None
    packed=base64.b64encode(zlib.compress(tree.encode(),9)).decode()
    print("L",str(lo),str(hi),"depth",depth,dict(Counter(tree)),
          "preorder",packed if len(packed)<1800 else "deterministic tree SHA256 "+hashlib.sha256(tree.encode()).hexdigest(),
          flush=True)
    if holes:
        print("first open box:",*[str(x) for x in holes[0]],
              "all holes = ? leaves of specified tree; p,u hull:",
              *[str(f(b[i] for b in holes)) for i,f in ((2,min),(3,max),(4,min),(5,max))],flush=True)

for lo,hi in [(65,1800),(32,65),(24,32),(20,24),(16,20),(14,16),(12,14),(10,12),(8,10),(6,8),(4,6),(Q(57,16),4)]:
    cover(lo,hi,12 if lo>=12 else 10)
```
