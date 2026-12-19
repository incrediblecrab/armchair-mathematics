```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import base64, zlib
import sympy as sp

# Audit previously recorded high-range trees, without invoking the tree builder
# or its rejection routine. A leaf must prove its named inequality, not merely
# some exclusion. Use 96-bit outward rounding instead of the builder's 32 bits.
records = [
    (20,24,"eNpNT0EOwDAIepyePBmjH9j/HzHArVvTRECwNicnI3IiJgBAVFcVD0oUZmnkJST82DbfFE+wpko6C9jrYrTiNOMJFe6kGZplnwDMQbSgZ+YvGE/3f1TvcSrd9YugeCrIYXykW0GYtY222l/0/kGLZZFU49yaV1se"),
    (24,32,"eNpNTUkKADEMelx7ykkk/v8rE9O0DAiKSwJBEUKEMVykEQJf+HrXptGCttYq7CPYgqILsyiXqo6TnjAT5z99PlO/JD+B2i/g"),
    (32,65,"eNolisEJAEAIw4bzXn0VsfuvYjgh0ATqWLIixacnDUjVM6QJtuufuNCamQVoqBNL"),
    (65,1800,"eNoL8AoNgKAglwAvFzAbzggJAQCXOglu"),
]
def upper_root(x, bits=96):
    x=Q(x)
    assert x>=0
    S=1<<bits
    N=x.numerator*S*S; D=x.denominator
    k=isqrt(N//D)
    if k*k*D!=N:k+=1
    assert (k==0 or (k-1)**2*D<N) and N<=k*k*D
    return Q(k,S)

def check_high(reason, aI, pI, uI):
    a,A=aI; p,P=pI; u,U=uI
    if reason=="b":
        # Necessary: p_actual *((1-u_actual+a_actual)^2+a_actual^2)>a_actual.
        return P*((1-u+A)**2+A*A)<=a

    B=2*A*(1-2*p*(1-U))-8*(p*a)**2
    if reason=="T":return B<=u*u
    assert B>u*u and 0<=u<=U<1
    E=B-u*u
    jL=2*P*A                         # upper bound on j/L
    K=jL+upper_root(E)                 # upper bound on -lambda_n/L
    norm=min((1+K)**2*B,(1-u+jL)**2*U*U+(1+K)**2*E)
    s=1+(1-2*P)*a
    e0=p*(1-U)**2/4; e1=P*(1-u)**2/4
    assert 0<=e0<=e1<s
    xlo=max(0,s-2*upper_root(norm)/(1-U),
            ((s-e1/2)**2-4*norm/(1-U)**2)/(s-3*e0/4))
    xhi=min(1,2*P*(1-u+A))
    if reason=="J":return xlo>xhi
    if xlo>xhi:return False           # require the named inequality
    r=p*(1-U)/2
    rho=(1+r*r)/(1+r)**2
    if reason=="D":return rho<=4*p*p*xlo*xlo
    if reason=="R":
        vmax=min(1-xlo*xlo,(1-xlo)*(xhi+K))
        return (xlo*xlo+vmax>0 and
                (xlo*xlo+vmax)*(1-2*P*(1-u+A))>=rho*vmax)
    assert reason=="C"
    slack=max(0,1-2*P*(xhi+A),2*p*(xlo+a)-1)**2
    slack+=4*p*a/(1-2*p*a)*max(0,1-P*(xhi+2*A+1-u))**2
    return 2*max(0,upper_root(rho)-2*p*xlo)**2<=slack

total=Counter()
last=20
for low,high,encoded in records:
    assert low==last
    last=high
    tokens=iter(zlib.decompress(base64.b64decode(encoded)).decode())
    ui=upper_root(Q(2,low),32)
    assert ui*ui>=Q(2,low)
    def audit(pI,uI):
        tag=next(tokens)
        if tag in ("P","U"):
            target=pI if tag=="P" else uI
            l,r=target; m=(l+r)/2
            assert l<m<r
            for half in ((l,m),(m,r)):
                audit(half if tag=="P" else pI,half if tag=="U" else uI)
        else:
            assert check_high(tag,(Q(1,high),Q(1,low)),pI,uI),(tag,pI,uI)
            total[tag]+=1
    audit((Q(0),Q(1,2)),(Q(0),ui))
    assert next(tokens,None) is None
assert last==1800
print("Independent exact replay [20,1800]:",sum(total.values()),"named leaves",dict(total))

# Algebraic checks on the two nonstandard relaxations. The second identity
# is the exact loss in replacing the edge inequality by its worst center.
z,s,e,x,y,w=sp.symbols('z s e x y w',positive=True)
assert sp.expand(z*(s-z)**2-e*((s-e/2)**2-(s-3*e/4)*z)
                 -(z-e)*(z-s+e/2)**2)==0
assert sp.factor((1-w*x)**2/x+(1-w*y)**2/y
                 -(x-y)**2/(x*y*(x+y))-(x+y)*(w-2/(x+y))**2)==0
# Compression comparison: maximum of (rho*n^2/(2*(c^2+V))-2)*V
# is bounded by 2*(n*sqrt(rho)/2-c)^2 when n*sqrt(rho)/2>=c.
A,c,V=sp.symbols("A c V",positive=True)
assert sp.factor(2*(A-c)**2-(2*A*A/(c*c+V)-2)*V
                 -2*(V+c*c-A*c)**2/(c*c+V))==0

# Check the analytic handoff above 1800 without decimals or strict-endpoint
# assumptions: n*delta>t^2/4 and the unshifted row norm give this xlo.
eta=Q(1,30)
xlo=1-2*eta*(1+eta)/(1-eta)
nLhi=2*(1+Q(1,1800))/xlo
rlo=(1-eta)/(2*nLhi)
rhohi=(1+rlo*rlo)/(1+rlo)**2
assert xlo>Q(13,14) and nLhi<Q(13,6) and rlo>Q(1,5)
assert rhohi<4*(xlo/nLhi)**2
print("L>=1800: c/L >=",xlo,"; n/L <=",nLhi,"; sqrt(delta/b) >=",rlo,
      "; rho <=",rhohi,"< 4(c/n)^2 via",4*(xlo/nLhi)**2)

# Audit the *outer* low-range coverage independently of the loops in turn 6.
# Enumerate a larger rectangle, dropping only pairs contradicting a named
# necessary inequality. Check that the retained pairs coincide exactly.
S=65536
raw=[(S,57*S//16,11),(57*S//16,4*S,3)]+[(k*S,(k+1)*S,3) for k in range(4,20)]
expected=[21,65,204,458,894,1586,2616,4082,6090,8762,12228,16634,
          22134,28898,37104,46946,58626,72362]
assert all(v[1]==w[0] for v,w in zip(raw,raw[1:]))
assert raw[0][0]==S and raw[-1][1]==20*S
for (lo,hi,nmin),want in zip(raw,expected):
    # For L<=20, m<L(L+1)<=420; a nonbipartite connected graph has n<=m.
    pairs={(n,m) for n in range(2,421) for m in range(1,421)
           if n>=nmin and (n-1)*S>2*lo and n<=m<=n*(n-1)//2
           and m*S*S<hi*(hi+S) and 2*m*S<=n*hi}
    M=(hi*(hi+S)-1)//(S*S)
    original={(n,m) for n in range(max(nmin,2*lo//S+2),M+1)
              for m in range(n,min(M,n*(n-1)//2,hi*n//(2*S))+1)}
    assert pairs==original and len(pairs)==want
print("Low-range root coverage checked:",sum(expected),
      "band-labelled (n,m) boxes; boundary overlaps allowed.")
zero=[0,0,0,0,1,25,437,10881,294403]
one=[1,2,6,21,111,809,8218,65966,118883]
assert sum(zero)+sum(one)==499764
print("Finite inertia totals, zero / one / two or more:",
      sum(zero),sum(one),0,"; residue m <",
      Q(57,16)*Q(73,16),"< 17.")
```
