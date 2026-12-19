```python
# Standalone verifier for the final subdivision certificate (turns 9 and 10).
# It has no search routine. Each leaf checks the inequality named in the
# serialized proof, rather than asking the builder which rule it would use.
from fractions import Fraction as Q
from math import isqrt
from collections import Counter
import base64, zlib, hashlib

low_data = [
 (1,Q(57,16),11,"eNoLCgoKCQkBYSQAAEtLBt0="),
 (Q(57,16),4,3,"eNpdjEEKADEMAh8XsLdQxCd4zHH/zybtntaAChnM5KMqkq4CGHahsGOFlMk6vwngUpiK4XaXWDaC9g6Gmu8b69GP7tFGMQgXxSPpuo799QLmxTJY"),
 (4,5,3,"eNqVkEEOxCAMAx9HSW9VZPkJHHPk/9oYaOlKe9lIDU4VD26v6wJa6+i9wytx5kANVlnWUJwll6yUchzHpTIsC9l6jQgz1NKGtjCHvGGQTy/sBmSRzFsf/233Nk5JmSRhEyP/+QXaLS/1xc1PmdlBRiCQoBFHJEk3PViZZkb/wczmeDUIDREzJGJGHAgsgv5bcMy7bTsJTMs40hHuKag42j6HZa/iHvjWfMk5PJL/1wcXQ6uz"),
 (5,6,3,"eNq9kDEOBCEMAx/HErpVZOUJlJT8XxdCgGWPa8+FCRaMEffdFCOAYLpU95TmOddYawVHQWqbQjGkXCUXIh1s0VMUgpnrEpHOSIRJ0NN6PMKvPRZ2yDLFsduCGpFRxYENx51KBcmAGMMkp52MRd7N/gCydUjrAM8iJmCrYS3Gc3i2TMPRgP5LZG1aZjWthKyiNxVmLzB8N7j9JHd0GwvayzbSEZlOSAMNEpwxlgF4cbCudcKSHFKxUOQd7ZkMfQUeyR7Itpf/6wP31hw/"),
 (6,7,3,"eNrlkksOgzAMRA8XMDtkjXwElllyf9XGhTi/tvvOwlYzZN60Zd8frSqokmu5tFfSJxg4DsJ2j2QfUzoOTkHLAlHFm0z6ZObVbr0XpTahGzZRJaOkruyhFEMzc5uNcXZDqdYtBJzRlGVADiRdGZvRMhCWY78Om4OFydJCUgqxFdI6sZOXmbTSQ4tq1lUGn8awSVWFsiKti9dh8jrhVXnGZ1Q/HCUFdcp5gsWI3BF5SNx+5FQgZLzzNX2O4G+IO1jKiwT95yim0jxzKyFXyhMDj5n93EB/i5nRSqI9NmV8N5hyfanOMk+ER05lUTTEDJHHGRrEEs592bEMjuUf9QI8d+u2"),
 (7,8,3,"eNrtkk0SgzAIhQ+XluwchuEIXXr/dfODigGT1HbZt4CMvPC+UZflrKeIsoLoUbV42t2vF+aSawyN0mXipO7lKBtkTcgPjhbIa8FNsimIOuSUhGEreWE3rNe0qEUoBCUNFEE0BFLCmMVrNGgoXzThGb6EBxtey7jS1uiq6XdIs40uG+qS1QBXXtC8N6DXJqtHNNF21DMrFtQuq/dXdssslAcUK89vgXAAwM4bgXH4pwRXkZK4pjoZGmdSSozNSTHfJun97O9XEThVBlupy0xK3CzI9wsz0FnsOcFxtsZjI3g2tvvAcXG7TdtcV5kDoPGIiVkCkwdbi/HUVDaWfCgWKGB85agxyNbAu8GMjzlDGrMzlhMCd6bsDW/N7kz+mtYbdn8veQ=="),
 (8,9,3,"eNrtlMFygzAMRD/OaXxjNJr9BI79/3NKHBuEJWEEnV6qg+UZVtq3Cck0qfW1FpdKtR61Jrt2w0mpZQNjKXdFWTDPMzFn0bhvSbakGn+cY6YKQjK8S0sDrSv28GiULhee7NBFGu0OLsfKzvpXWuCpsNOC9Tnqkj36N+8vephQo8jBbjgi6rI5Kft4+oXlxX/tRONQPNjxyI4nMr5xWxtLGGtDmcxQ9C4/k5LOfGO9/6ZAlAYPG54G4fPRZ3UxxDg43Qx+iV7AwoY9RZvHf3WHwC4e/TZex7jFgY1znieP/pabu2n/vNX+wLWZhl2ztKk+hlHMR1mPQA6W5a96Lqu4K+hT2yG6Ywj6zDrSzeBwhOQIjAnpQWcGaDsAQw9Vj2M5NTks9c9diKnXKuL69sDUomrHpPCE2Arh6KQQpgxCBkO0l8FT3SG6RXJZcOlx/OF//VG9AJOvQyI="),
 (9,10,3,"eNrtlE1uxSAMhA9Hn7KLLDRHyDL3XzfvlfxibAOmi6qzgETxmPkcJfMs6fVU3BWSvk7NBnG9AqufnhFvmXvuLZdlIWULZe1HG0+tOPSyBXYL8XNzX1h9joQp4T3gxG21OQtxA5OeXZ4oMJEYQFQslaf0FuKnR89yvDWMYGXIVyL1ghkEDVoSvE5PqXiNr7VxAut5QfZhPC8G8MsD2PkpvXt6Q2yLwxj0eTDfiyu2xk2J+8TOlqZvYar5M/dyyqAHJ8mcaYlDiTsAZUJKhDrgDZX6/nZ9hBa4k41q0HJIR9IqMIGMyI+slVGlMsFcWBphXIkEgCIBjSSoYskzQ8/cE7oj+Wa2ZaVfzXoZ4ZGLDza5Bpsq4kCfk3seawxyjsEejBH8MUbzYQ/KyArdPSC3IL1FbwfIDUhpgC4/FDuJ9h43FDOVzWj2QrOiYEWrUzVu94wRTT6oNuQ22FwwePD0QLfkHmgOZA4oBsYBsR55vazK+oHVg2oHVDrXOVY51ThU9D7/19/SN5NGEQc="),
]
high_data = [
 (10,12,"eNotTkESACEIepyePDFMfqP/HxfYikoUMSxGmMCBLm1yIQwDUawr4RGgCqw8gsSifNTlbpSOMgqq0zJxtVDe5HORvtE3HmrtaztP4z9q6C/x7NH6AGzuNcY="),
 (12,14,"eNoljEEKAFEIQg9nq1Yi3/tfZbQBCXtmNHe53jVjI/1AB0yBkglUri1BouHM5AIT1chIWW0BoVl9wd6zDr33PvTkIxI="),
 (14,20,"eNoli0EKADAIwx5XT55Kmf//yuIGNTSKHneTMYUkzIpGcgBSKtOAo39fe4t+vwGpcy7BMBf3"),
 (20,32,"eNoL8AoNCA3w8goCU84BIIaLS4CzS0BoEJAJpINcAoBqQCgkJAQAWQoOYQ=="),
 (32,65,"eNoL8AoNAKIgFyDp4gxiegWFAABGnQZq"),
 (65,1800,"eNoL8AoNACEXMAIyQkIAOdUFzA=="),
]

def root(x,upper=True,bits=80):
    q=Q(x)
    N=q.numerator<<(2*bits); D=q.denominator
    i=isqrt(N//D)
    assert i*i*D<=N<(i+1)**2*D
    return Q(i+int(upper and i*i*D<N),1<<bits)
def ceil(x):return -((-x)//1)
def rho(r):return (1+r*r)/(1+r)**2

def low_leaf(tag,n,m,box):
    (l,h),(t,T),(d,D)=box
    c=Q(2*m,n); k=n-2
    l=max(c,l); h=min(h,Q(n-1,2),root(2*m-n+1))
    if tag=='N':return l>h or 2*l>=n-1
    t=max(t,root(n-1,False)-1,m/h-1,(l-1)/2)
    T=min(T,h,n//2-1,root(Q(2*m-n,2)))
    if tag=='T':return t>T or (T+1)**2<=n-1 or h*(T+1)<=m

    def tracecap(x):
        disc=k*(2*m*(k+1)-(k+2)*x*x)
        return (root(disc)-x)/(k+1) if disc>=0 else Q(-1)
    h=min(h,tracecap(t));T=min(T,tracecap(l))
    E=2*m-l*l-t*t-(l+t)**2/k
    if tag=='E':return l>h or t>T or h*(T+1)<=m or E<0
    assert E>=0 and t>0
    K=(h+T)/k+root(Q(k-1,k)*E)
    W=(c+1-Q(n,2))**2+max(0,n-c-2-T,c+2+t-n)**2/Q(k)
    V=min((Q(n*n,4)-(t+1)**2-W)/2,h*h-c*c,(h-c)*(c+K))
    s=(n*(V+c*c))//1
    V=Q(2*(s//2),n)-c*c
    assert V>=0
    dev=root((n-1)*V)
    B=min(n-1,(h*K)//1,(c+dev)//1,m-ceil(t*(t+1)/2))
    assert B>=1
    d=max(d,ceil(c-dev),int(t*t/(4*B))+1)
    D=min(D,(2*m-l*(l+1))//(n-1-h))
    B=min(B,2*m-(n-1)*d)
    if tag=='G':return d>D or B<max(c,l,d) or (B-c)*(c-d)<0
    assert 1<=d<=D and B>=max(c,l,d)
    alpha=min(1,(K+D-1+D/t)/(K+t))
    if tag=='P':return t*t>=4*B*D*alpha**2
    if tag=='F':
        assert D==1 and t>1
        for b in range(2,B+1):
            # Independently find the least number of nonisolates in G-u.
            v=next(v for v in range(n) if v*(v-1)>=2*(m-b))
            k0=max(0,b+v+1-n)
            rb,r1=root(b),root(b-1)
            change=(1+k0*(1-root(Q(1,2)))/(rb*r1))/(rb+r1)
            if t*change<min(alpha,(b-1)/((b-1)+(t-1/t)**2)):return False
        return True
    V=min(V,(B-c)*(c-d))
    r=rho(root(Q(d,B),False))
    if tag=='R':return Q(n,2)*(1-r*V/(V+c*c))>=T+1
    if tag=='D':return n*n*r<=4*c*c
    assert tag=='C'
    return W>=2*max(0,n*root(r)/2-c)**2

def high_leaf(tag,box):
    (a,A),(p,P),(u,U)=box
    v=1-U
    if tag=='n':return p*(2+a)>=1
    bnd=2*A*(1-2*p*v)-8*(p*a)**2
    if tag=='T':return bnd<=u*u
    tail=bnd-u*u
    K=2*P*A+root(tail)
    F=min((1+K)**2*bnd,(1-u+2*P*A)**2*U*U+(1+K)**2*tail)
    beta=min(1-p*a,P*K/a)
    w=v*v/(4*beta)
    # Certify each increase of w solely by the necessary strict inequality
    # t_actual^2 < 4*delta*b*alpha_actual^2.
    top=Q(2)
    def certified(wtest):
        mu=P*wtest*(1+A/v)-a
        z=min(1,(K+mu)/(K+v))
        return z<0 or v*v>=4*wtest*beta*z*z
    if w<top:
        if certified(top):w=top
        else:
            for i in range(7):
                m=(top+w)/2
                if certified(m):w=m
                else:top=m
    s=1+(1-2*P)*a
    X=min(1,2*P*(1-u+A))
    x=max(0,s-root(F/w))
    for y in (w,w/2):
        if P*y<s:
            x=max(x,((s-P*y/2)**2-F/y)/(s-3*p*y/4))
    if tag=='J':return x>X
    assert 0<=x<=X<=1
    r=rho(p*root(w/beta,False))
    if tag=='D':return r<=4*p*p*x*x
    if tag=='R':
        V=min(1-x*x,(1-x)*(X+K))
        return x*x+V>0 and 1-r*V/(x*x+V)>=2*P*(1-u+A)
    assert tag=='C'
    W=max(0,1-2*P*(X+A),2*p*(x+a)-1)**2
    W+=4*p*a*max(0,1-P*(X+2*A+1-u))**2/(1-2*p*a)
    return W>=2*max(0,root(r)-2*p*x)**2

S=65536
tot=Counter(); digest=hashlib.sha256()
def verify_forest(code,roots,high):
    text=zlib.decompress(base64.b64decode(code))
    digest.update(len(text).to_bytes(4,'little')+text)
    stream=iter(text.decode())
    counts=Counter()
    def descend(n,m,box):
        tag=next(stream)
        axes={'P':1,'U':2} if high else {'l':0,'t':1,'d':2}
        if tag not in axes:
            ok=high_leaf(tag,box) if high else low_leaf(tag,n,m,box)
            assert ok,(tag,n,m,box)
            counts['leaves']+=1
            return
        i=axes[tag];x,y=box[i]
        if high:q=(x+y)/2
        elif i==2:q=(x+y)//2
        else:q=Q(((x+y)*S)//2,S)
        right=q+int(tag=='d')
        assert x<=q<y and right<=y and (q>x or tag=='d')
        for interval in ((x,q),(right,y)):
            descend(n,m,box[:i]+(interval,)+box[i+1:])
        counts['splits']+=1
    for n,m,box in roots:
        descend(n,m,box);counts['roots']+=1
    assert next(stream,None) is None
    assert counts['leaves']==counts['roots']+counts['splits']
    tot.update(counts)
    return counts

endpoint=Q(1)
for lo,hi,nmin,code in low_data:
    lo,hi=Q(lo),Q(hi)
    assert lo==endpoint
    endpoint=hi
    # This independent outer loop checks the whole rectangle n,m<=110:
    # trees are bipartite, so n<=m<L(t+1)<=110 for L<=10.
    roots=((n,m,((lo,hi),(Q(0),hi),(1,2*m//n)))
           for n in range(2,111) for m in range(1,111)
           if n>=nmin and n-1>2*lo and n<=m<=n*(n-1)//2
           and m<hi*(hi+1) and 2*m<=n*hi)
    c=verify_forest(code,roots,False)
    print("L",lo,hi,"low, independently verified:",dict(c),flush=True)
for lo,hi,code in high_data:
    assert lo==endpoint
    endpoint=hi
    U=root(Q(2,lo),True,32)
    assert U*U>=Q(2,lo)
    c=verify_forest(code,[(0,0,((Q(1,hi),Q(1,lo)),(Q(0),Q(1,2)),(Q(0),U)))],True)
    print("L",lo,hi,"high, independently verified:",dict(c),flush=True)
assert endpoint==1800
print("Complete reduction outside residue:",dict(tot),"open 0; framed preorder SHA256",digest.hexdigest())
```
