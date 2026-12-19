```python
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import base64, zlib

# Independent audit of the remaining [14,20] band, with no integer n,m
# enumeration. Also test how far down the same certificate works, to make
# the final replay smaller. Coordinates: a=1/L, p=L/n, u=(L-t)/L.
def rt(x, up, bits):
    x=Q(x)
    N=x.numerator << (2*bits)
    D=x.denominator
    k=isqrt(N//D)
    return Q(k+int(up and k*k*D!=N),1<<bits)

def reason(box,bits):
    a,A,p,P,u,U=box
    v=1-U
    assert a>0 and 0<v<=1 and 0<=p<=P<=Q(1,2)
    if p*(2+a)>=1:return 'n'
    if P*((1-u+A)**2+A*A)<=a:return 'b'
    if P*(1-2*u+2*A+A*A)<=a:return 'h'
    B=2*A*(1-2*p*v)-8*(p*a)**2
    if B<=u*u:return 'T'
    E=B-u*u
    jmax=2*P*A
    K=jmax+rt(E,True,bits)                    # -lambda_n/L <= K
    F=min((1+K)**2*B,(1-u+jmax)**2*U**2+(1+K)**2*E)
    beta=min(1-p*a,P*K/a)                    # b_max_degree/n <= beta
    if beta<=0:return 'k'

    # Prove delta/L >= p_actual*w. Under the opposite assumption the
    # projected deletion estimate gives (1-u_actual)^2 < 4*w*beta*alpha^2.
    # alpha bounds ||Pw||^2 from turn 6; the clipped ratio is increasing
    # in K, even when its unclipped form would exceed one.
    w=v*v/(4*beta)
    def enough(y):
        d=P*y
        alpha=min(1,(K+d-a+A*d/v)/(K+v))
        if alpha<0:return True  # <w,Hw>/L >=0; the assumed degree range is empty
        return 4*y*beta*alpha**2<=v*v
    upper=Q(2)
    if upper>w:
        if enough(upper):w=upper
        else:
            for _ in range(7):
                candidate=(w+upper)/2
                if enough(candidate):w=candidate
                else:upper=candidate
    # Generalized Hong at the Perron vector and the strict edge upper bound.
    if w*(1-P*(A+1))>=1-2*u+A:return 'g'
    s=1+(1-2*P)*a
    ell=max(0,s-rt(F/w,True,bits))
    hi=min(1,2*P*(1-u+A))
    # Since e=p_actual*y <= delta/L, the affine row minorant applies for
    # every y<=w with P*y<s. Use two choices to reduce interval dependency.
    for y in (w,w/2):
        if P*y<s:
            ell=max(ell,((s-P*y/2)**2-F/y)/(s-3*p*y/4))
    if ell>hi:return 'J'
    r=p*rt(w/beta,False,bits)
    if r>1:return 'k'
    rho=(1+r*r)/(1+r)**2
    if rho<=4*(p*ell)**2:return 'D'
    ymax=min(1-ell**2,(1-ell)*(hi+K))
    if ell**2+ymax>0 and (1-2*P*(1-u+A))*(ell**2+ymax)>=rho*ymax:return 'R'
    W=max(0,1-2*P*(hi+A),2*p*(ell+a)-1)**2
    W+=4*p*a/(1-2*p*a)*max(0,1-P*(hi+2*A+1-u))**2
    if W+4*(p*(v+a))**2>1:return 'V'
    if 2*max(0,rt(rho,True,bits)-2*p*ell)**2<=W:return 'C'
    return None

def cover(lo,hi,depth):
    root=(1/Q(hi),1/Q(lo),Q(0),Q(1,2),Q(0),rt(2/Q(lo),True,32))
    def build(box,level):
        tag=reason(box,48)
        if tag:return tag
        if level==depth:return '?'
        axis=2+(level%2)*2
        mid=sum(box[axis:axis+2])/2
        l=box[:axis+1]+(mid,)+box[axis+2:]
        r=box[:axis]+(mid,)+box[axis+1:]
        return ('P' if axis==2 else 'U')+build(l,level+1)+build(r,level+1)
    tree=build(root,0)
    it=iter(tree); holes=[];count=Counter();stronger=Counter()
    def replay(box):
        tag=next(it)
        if tag in ('P','U'):
            axis=2 if tag=='P' else 4
            a,b=box[axis:axis+2];m=(a+b)/2
            assert a<m<b
            for pair in ((a,m),(m,b)):
                replay(box[:axis]+pair+box[axis+2:])
        elif tag=='?':holes.append(box)
        else:
            assert reason(box,48)==tag
            alt=reason(box,96)
            assert alt is not None
            if alt!=tag:stronger[tag,alt]+=1
            count[tag]+=1
    replay(root)
    assert next(it,None) is None
    data=base64.b64encode(zlib.compress(tree.encode(),9)).decode()
    print("L",str(lo),str(hi),"closed leaves",dict(count),"open",len(holes),
          "96-bit changed reasons",dict(stronger),"full preorder",data,flush=True)
    if holes:
        print("first explicit open (a,p,u) box",*[str(x) for x in holes[0]],
              "; all open boxes are the ? leaves of the printed preorder",flush=True)
    return not holes

for lo,hi in [(65,1800),(32,65),(20,32),(14,20),(12,14),(10,12),
              (8,10),(7,8),(6,7),(5,6),(4,5),(Q(57,16),4)]:
    cover(lo,hi,10 if lo>=8 else 8)
```
