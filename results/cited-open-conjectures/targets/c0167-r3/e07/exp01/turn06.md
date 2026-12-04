```python
from math import isqrt
from collections import Counter
import hashlib, zlib, base64

S=65536
S2=S*S
def cd(a,b): return -((-a)//b)
def up(a):
    s=isqrt(a)
    return s+(s*s<a)
def dist(a,b,c,d):return max(0,a-d,c-b)

# Strengthen the deletion inequality without assuming a simple second eigenvalue.
# B=A(G-v), w=1_N(v)/sqrt(delta), H=B+(delta/t)ww'. Sylvester inertia
# in tI-A gives lambda_2(H)=t. Let P project onto two top eigenvectors of H.
# Min-max on ran(P) gives lambda_2(B)>=t-(delta/t)||Pw||^2.
# If lambda_n(A)>=-K, then H>=-KI and
# ||Pw||^2 <= (K+<w,Hw>)/(K+t) <= (K+delta-1+delta/t)/(K+t).
# For a leaf with neighbor of degree k, the H-spectral measure at w has
# mean 1/t and variance k-1. Cantelli gives the additional bound
# ||Pw||^2 <= (k-1)/((k-1)+(t-1/t)^2), for t>1.
def check(n,m,l,h,t,T,d,D):
    if n*S<=2*l+S or m*S2>=h*(h+S):return 'e'
    l=max(l,2*m*S//n)
    h=min(h,up((2*m-n+1)*S2))
    t=max(t,isqrt((n-1)*S2)-S,m*S2//h-S,(l-S)//2,l-up(2*h*S))
    T=min(T,h,up((2*m-n)*S2//2),(n//2-1)*S)
    if l>h or t>T or (T+S)**2<=(n-1)*S2 or h*(T+S)<=m*S2:return 't'
    k=n-2
    c=2*m*S//n; C=cd(2*m*S,n)
    j=(l+t)//k; J=cd(h+T,k)
    E=2*m*S2-l*l-t*t-(l+t)**2//k
    if E<0:return 'E'
    K=J+up(cd(E*(k-1),k))
    B=min(n-1,h*K//S2,2*m-(n-1)*d)
    if B<1:return 'b'
    F=min((T+J)**2*(h-t)**2+(h+K)**2*E,
          (h+K)**2*(2*m*S2-2*l*t-(l+t)**2//k))
    W=dist(c+S,C+S,n*S//2,n*S//2)**2
    W+=dist(n*S-C-2*S-T,n*S-c-2*S-t,0,0)**2//k
    V=min((n*n*S2//4-W-(t+S)**2)//2,(h-c)*(C+K),h*h-c*c)
    if V<0:return 'V'
    sq=(V*n*n+4*m*m*S2)//(n*S2)
    vn=n*(sq-sq%2)-4*m*m
    if vn<0:return 'v'
    V=min(V,cd(vn*S2,n*n))
    B=min(B,(2*m+isqrt((n-1)*vn))//n)
    if B<1:return 'b'
    d=max(d,t*t//(4*B*S2)+1,cd(2*m-isqrt((n-1)*vn),n))
    if (n-1)*S>h:
        D=min(D,(2*m*S2-l*l-l*S)//(((n-1)*S-h)*S))
    if d>D or B*S<l:return 'd'
    B=min(B,2*m-(n-1)*d)
    if B<d or 4*B*D*S2<=t*t:return 'd'
    # Deleting a maximum-degree vertex leaves a component of radius >=t.
    # This component alone has at least t(t+1)/2 edges by Hong.
    B=min(B,m-cd(t*(t+S),2*S2))
    if B<d:return 'b'
    if t:
        pn=t*(K+(D-1)*S)+D*S2;pd=t*(K+t)
        if pn<pd and 4*D*B*S2*pn*pn<=t*t*pd*pd:return 'p'
    r=isqrt(d*S2//B)
    rho=cd(S*(S2+r*r),(S+r)**2)
    V=min(V,max(0,B*S-c)*max(0,C-d*S))
    rem=2*m%n
    vl=rem*(n-rem)*S2//(n*n)
    bmin=max(cd(l,S),t*t//(4*D*S2)+1)
    if bmin>B:return 'b'
    vl=max(vl,(max(0,bmin*S-C)**2+max(0,c-D*S)**2)//n)
    if vl>V:return 'v'
    if n*S*(S*(c*c+V)-rho*V)>=2*(T+S)*S*(c*c+V):return 'R'
    if n*n*rho*S<=4*c*c:return 'D'
    if 2*max(0,n*up(rho*S)-2*c)**2<=4*W:return 'C'
    if n*r*S2 >= (T+S)*(S2+r*r):return 'K'
    s=l+S-J
    diag=dist(c*S,C*S,j*l,J*h)**2
    F-=n*(diag+vl*S2)
    if F<0:return 'f'
    if n*d*S2*max(0,s-C)**2>F:return 'J'
    e=d*S
    if e<=s and n*e*((2*s-e)**2-(4*s-3*e)*C)*S>4*F:return 'A'
    if D==1 and t>S:
        # Exact necessary comparison: t*Delta R<||Pw||^2 (true t).
        # For actual neighbor degree u, at most n-1-vmin vertices can
        # be leaves at that neighbor: m-u surviving edges need vmin
        # nonisolates.  Each other nonleaf neighbor saves 1-1/sqrt(2)
        # in the sum of inverse square roots appearing in Delta R.
        possible=False
        for u in range(2,B+1):
            vmin=(1+isqrt(1+8*(m-u)))//2
            vmin+=(vmin*(vmin-1)<2*(m-u))
            nonleaf=max(0,u-(n-1-vmin))
            # Delta R >= 1/(sqrt(u)+sqrt(u-1)) + nonleaf*(1-1/sqrt(2))*
            #              (1/sqrt(u-1)-1/sqrt(u)).
            ru=up(u*S2); rv=up((u-1)*S2)
            loss=S2//(ru+rv)
            loss+=nonleaf*(S-up(S2//2))*S**3//(ru*rv*(ru+rv))
            # loss is rounded DOWN in units 1/S.
            cn=(u-1)*S2*t*t;cx=cn+(t*t-S2)**2
            if (t*loss*pd < S2*pn and t*loss*cx < S2*cn):
                possible=True;break
        if not possible:return 'w'
    return l,h,t,T,d,D

def bands():
    yield S,57*S//16,11
    yield 57*S//16,4*S,3
    for i in range(4,20):yield i*S,(i+1)*S,3

def run(depth):
    for low,high,nmin in bands():
        counts=Counter();holes=[];trans=bytearray()
        maxm=cd(high*(high+S),S2)-1
        roots=[(n,m) for n in range(max(nmin,2*low//S+2),maxm+1)
               for m in range(n,min(maxm,n*(n-1)//2,high*n//(2*S))+1)]
        def visit(n,m,box,i):
            ans=check(n,m,*box)
            if isinstance(ans,str):
                counts[ans]+=1;trans.extend(ans.encode());return
            l,h,t,T,d,D=ans
            assert all(x<=y<=z<=w for x,y,z,w in zip(box[::2],ans[::2],ans[1::2],box[1::2]))
            if i>=depth or (h-l<=1 and T-t<=1 and d==D):
                counts['?']+=1;holes.append((n,m,*ans));trans.append(63);return
            if d<D and (i>=2 or (h-l<=1 and T-t<=1)):axis=4
            elif h-l>=T-t and h-l>=2:axis=0
            else:axis=2
            mid=(ans[axis]+ans[axis+1])//2
            left=list(ans);right=list(ans)
            left[axis+1]=mid
            right[axis]=mid+(axis==4)
            assert left[axis]<=left[axis+1] and right[axis]<=right[axis+1]
            trans.append({0:76,2:71,4:77}[axis])
            visit(n,m,tuple(left),i+1);visit(n,m,tuple(right),i+1)
        for n,m in roots:visit(n,m,(low,high,0,high,1,2*m//n),0)
        # Separate decoder: reconstruct contracted boxes; verify every leaf's
        # reason and the endpoint convention on every real/integer split.
        it=iter(trans);nh=[0]
        def replay(n,m,box):
            token=chr(next(it))
            ans=check(n,m,*box)
            if token not in 'LGM':
                if token=='?':
                    assert (n,m,*ans)==holes[nh[0]]
                    nh[0]+=1
                else: assert ans==token
                return
            assert isinstance(ans,tuple)
            axis='LGM'.index(token)*2
            a,b=ans[axis:axis+2];mid=(a+b)//2
            i1=(a,mid);i2=(mid+int(token=='M'),b)
            assert a<=mid<b and i1[1]+int(token=='M')==i2[0]
            for interval in (i1,i2):
                replay(n,m,ans[:axis]+interval+ans[axis+2:])
        for n,m in roots:replay(n,m,(low,high,0,high,1,2*m//n))
        assert next(it,None) is None and nh[0]==len(holes)
        print("band",low,high,"/65536; roots",len(roots),"leaves",dict(counts),
              "sha256",hashlib.sha256(trans).hexdigest(),flush=True)
        if holes:
            # All holes are reproducible from the deterministic visit procedure.
            print("open (n,m) groups",len({x[:2] for x in holes}),"first 5 boxes",holes[:5],flush=True)

run(11)
```
