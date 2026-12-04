```python
from math import isqrt
from collections import Counter
import hashlib, base64, zlib

# Below L=20 enumerate integer n,m first, then bisect L and t.
# All spectral coordinates are integers in units 1/S. No floating point.
S=1<<16
S2=S*S
def ceildiv(x,y): return -((-x)//y)
def su(x):
    k=isqrt(x)
    return k+(k*k!=x)
def dist(a,b,c,d): return max(0,a-d,c-b)

def check(n,m,l,h,t,T,dlo=1,dhi=None):
    if dhi is None:dhi=2*m//n
    # Return either an exclusion letter or tighter closed t and degree bounds.
    # A sign eigenvector gives a connected bipartition with both radii >=t:
    # start with two opposite-sign components and absorb adjacent vertices.
    # Hong on each part and at least one cross edge give 2t^2+n <= 2m.
    if n*S<=2*l+S or m*S2>=h*(h+S):return 'e'
    if l*n>2*m*S and h*n<2*m*S:raise ArithmeticError()
    l=max(l,ceildiv(2*m*S,n)-1)  # safe lower bound on c
    h=min(h,su((2*m-n+1)*S2))
    t=max(t,isqrt((n-1)*S2)-S,m*S2//h-S,(l-S)//2,l-su(2*h*S))
    T=min(T,h,su((2*m-n)*S2//2))
    if l>h or t>T or (T+S)**2<=(n-1)*S2 or h*(T+S)<=m*S2:return 't'
    k=n-2
    if k<=0:return 'e'
    c=2*m*S//n
    C=ceildiv(2*m*S,n)
    # j=(L+t)/(n-2) centers the tail exactly.
    j=(l+t)//k
    J=ceildiv(h+T,k)
    E=2*m*S2-l*l-t*t-(l+t)**2//k
    if E<0:return 'E'
    Z=su(E)
    # Tail deviations have sum zero, so even their most negative member
    # has absolute value at most sqrt(E*(k-1)/k).
    z=su(ceildiv(E*(k-1),k))
    B=min(n-1,h*(J+z)//S2,2*m-(n-1)*dlo)
    if B<1:return 'b'
    # -lambda_n*L bounds each degree: diagonal of (LI-A)(A-lambda_n I).
    F=min((T+J)**2*(h-t)**2+(h+J+z)**2*E,
          (h+J+z)**2*(2*m*S2-2*l*t-(l+t)**2//k))
    # Compression slack and upper bound on V, in units S^2.
    W=dist(c+S,C+S,n*S//2,n*S//2)**2
    W+=dist(n*S-C-2*S-T,n*S-c-2*S-t,0,0)**2//k
    V=min((n*n*S2//4-W-(t+S)**2)//2,
          (h-c)*(C+J+z),h*h-c*c)
    if V<0:return 'V'
    # Exact integrality: sum d_i^2 is even, since sum d_i=2m is even.
    sqmax=(V*n*n+4*m*m*S2)//(n*S2)
    sqmax-=sqmax%2
    vnum=n*sqmax-4*m*m  # n^2*V_actual <= vnum
    if vnum<0:return 'v'
    V=min(V,ceildiv(vnum*S2,n*n))
    B=min(B,(2*m+isqrt((n-1)*vnum))//n)
    if B<1:return 'b'
    dlo=max(dlo,t*t//(4*B*S2)+1,ceildiv(2*m-isqrt((n-1)*vnum),n))
    # Generalized Hong: A^2 1 <= (2m-delta(n-1))*1+(delta-1)*A1,
    # entrywise by summing degrees of nonneighbors. Multiply by Perron vector.
    if (n-1)*S>h:
        dhi=min(dhi,((2*m)*S2-l*l-l*S)//(((n-1)*S-h)*S))
    if dlo>dhi or B*S<l:return 'd'
    B=min(B,2*m-(n-1)*dlo)
    if B<dlo or 4*B*dhi*S2<=t*t:return 'd'
    # For b=B and delta=dlo the ratio is worst. r is a rounded-down
    # lower bound on sqrt(delta/b); rho is an upward-rounded value.
    r=isqrt(dlo*S2//B)
    rho=ceildiv(S*(S2+r*r),(S+r)**2)
    # V<= (b-c)(c-delta); integrality of c yields a nonzero lower V.
    V=min(V,max(0,B*S-c)*max(0,C-dlo*S))
    rem=2*m%n
    vl=rem*(n-rem)*S2//(n*n)
    # Exploit known presence of delta<=dhi and b>=L.
    bmin=max(ceildiv(l,S),t*t//(4*dhi*S2)+1)
    if bmin>B:return 'b'
    vl=max(vl,(max(0,bmin*S-C)**2+max(0,c-dhi*S)**2)//n)
    if vl>V:return 'v'
    s=l+S-J
    diag=dist(c*S,C*S,j*l,J*h)**2
    # Row F includes diagonal n*((c-jL)^2+V), and adjacent positions.
    F-=n*(diag+vl*S2)
    if F<0:return 'f'
    if n*dlo*S*max(0,s-C)**2*S>F:return 'J'
    e=dlo*S
    if e<=s and n*e*((2*s-e)**2-(4*s-3*e)*C)*S>4*F:return 'A'
    # V upper, or maximum possible nD-2V using the compression slack.
    # Use R >= n/2*(1-rho*V/(c^2+V)).
    if n*S*(S*(c*c+V)-rho*V)>=2*(T+S)*S*(c*c+V):return 'R'
    if n*n*rho*S<=4*c*c:return 'D'
    # sqrt(rho_real) <= sr/S
    sr=su(rho*S)
    if 2*max(0,n*sr-2*c)**2<=4*W:return 'C'
    # Edgewise 2R/n >= 2sqrt(delta*b)/(delta+b) >= 2r/(1+r^2).
    if n*r*S2 >= (T+S)*(S2+r*r):return 'K'
    return l,h,t,T,dlo,dhi

# Deterministic subdivision transcript: implicit root order is (band,n,m);
# internal tags L,G (spectral bisections) and M (integer degree split).
# Diagnostic pass at modest depth to localize any needed additional inequalities.
def bands():
    yield S,57*S//16,11
    yield 57*S//16,4*S,3
    for i in range(4,20):yield i*S,(i+1)*S,3

def run(depth):
    for low,high,nmin in bands():
        hist=Counter();holes=[];transcript=bytearray()
        def visit(n,m,l,h,t,T,d,D,i):
            ans=check(n,m,l,h,t,T,d,D)
            if isinstance(ans,str):
                hist[ans]+=1;transcript.extend(ans.encode());return
            l,h,t,T,d,D=ans
            if i>=depth or (h-l<=1 and T-t<=1 and d==D):
                hist['?']+=1;holes.append((n,m,l,h,t,T,d,D))
                transcript.append(63);return
            if d<D and (i>=2 or (h-l<=1 and T-t<=1)):
                mid=(d+D)//2;transcript.extend(b'M')
                visit(n,m,l,h,t,T,d,mid,i+1);visit(n,m,l,h,t,T,mid+1,D,i+1)
            elif h-l>=T-t and h-l>=2:
                mid=(h+l)//2;transcript.extend(b'L')
                visit(n,m,l,mid,t,T,d,D,i+1);visit(n,m,mid,h,t,T,d,D,i+1)
            elif T-t>=2:
                mid=(T+t)//2;transcript.extend(b'G')
                visit(n,m,l,h,t,mid,d,D,i+1);visit(n,m,l,h,mid,T,d,D,i+1)
            else:raise ArithmeticError(ans)
        maxm=ceildiv(high*(high+S),S2)-1
        # Trees are excluded by the paper's bipartite theorem, so m>=n.
        for n in range(max(nmin,2*low//S+2),maxm+1):
            for m in range(n,min(maxm,n*(n-1)//2,high*n//(2*S))+1):
                visit(n,m,low,high,0,high,1,2*m//n,0)
        data=zlib.compress(bytes(transcript),9)
        print("band /65536",low,high,"leaves",dict(hist),"transcript sha256",
              hashlib.sha256(transcript).hexdigest(),"packed bytes",len(data),flush=True)
        if holes:
            # Compact explicit conservative cover of all open boxes. Each tuple
            # is (n_min,n_max,m_min,m_max,L_min,L_max,t_min,t_max,d_min,d_max).
            print("open hull (L,t scaled by 65536)",
                  (min(x[0] for x in holes),max(x[0] for x in holes),
                   min(x[1] for x in holes),max(x[1] for x in holes),
                   min(x[2] for x in holes),max(x[3] for x in holes),
                   min(x[4] for x in holes),max(x[5] for x in holes),
                   min(x[6] for x in holes),max(x[7] for x in holes)),
                  "first exact box",holes[0],flush=True)

run(5)
```
