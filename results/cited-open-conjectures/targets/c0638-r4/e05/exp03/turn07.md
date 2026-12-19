```python
from math import comb, factorial, isqrt
from fractions import Fraction
from time import monotonic

# Independent integer-only certificate for the four entire quartic bands.
# (x,y,r) encloses a complex number in the closed disk with center
# (x+iy)/S and Euclidean radius r/S.
B = 2048
S = 1 << B
one = (S, 0, 0)
L = 1024
M = 680
D = 10**48
Q = 10**24

def add(a,b):
    return a[0]+b[0], a[1]+b[1], a[2]+b[2]

def sub(a,b):
    return a[0]-b[0], a[1]-b[1], a[2]+b[2]

def scale(a,j):
    return a[0]*j, a[1]*j, a[2]*abs(j)

def mul(a,b):
    x,y,r = a
    u,v,e = b
    return ((x*u-y*v)>>B, (x*v+y*u)>>B,
            (((abs(x)+abs(y))*e + (abs(u)+abs(v))*r + r*e)>>B)+3)

def rotate(a,b):
    # The exact value enclosed by b is known to have modulus one.
    x,y,r = a
    u,v,e = b
    return ((x*u-y*v)>>B, (x*v+y*u)>>B,
            r+(((abs(x)+abs(y))*e)>>B)+3)

def inv(a):
    x,y,r = a
    g = max(abs(x),abs(y))
    assert g>r
    h = x*x+y*y
    return ((x<<(2*B))//h, ((-y)<<(2*B))//h,
            (r<<(2*B))//(g*(g-r))+3)

def root_power(a,j):
    z=one
    while j:
        if j&1:
            z=rotate(z,a)
        j//=2
        if j:
            a=rotate(a,a)
    return z

cl=ch=0
for _ in range(L.bit_length()-2):
    cl=isqrt(S*(S+cl)//2)
    ch=isqrt((S*(S+ch)+1)//2)+1
sl=isqrt(S*S-ch*ch)
sh=isqrt(S*S-cl*cl)+1
step=(cl,sl,ch-cl+sh-sl)  # exp(i*pi/L)

def occupation(n,k):
    t=factorial(n-k)*comb(n,k)**2
    total=t
    for q in range(k,n):
        t,rem=divmod(-t*(n-q)*(2*q)*(2*q+1),(q+1)**2*(q-k+1)*(q+k))
        assert not rem
        total+=t
    return total

def ceil(x):
    return -((-x.numerator)//x.denominator)

def band(m):
    start=monotonic()
    t0=m*m
    n=t0*t0
    ks=list(range(2*t0-3*m,2*t0-m+1))
    js=list(range(ks[0]-1,ks[-1]+2))
    H=1
    while 8*n*H*H<190*L*L:
        H+=1
    assert 4*H<=L
    # For 0<=u<=1/4, sin(pi*u)>=sqrt(8)*u by concavity.
    # (2.8), followed by Stirling, bounds the discarded Fourier nodes.
    arc=Fraction(6*t0,2**190)
    fac=factorial(n)
    alias=Fraction(2*fac*n**L,factorial(n+L))
    assert 2*n**L < (n+L)**L
    if n>=L:
        assert 2*(n-L)**L < n**L
        alias+=Fraction(2*fac,factorial(n-L)*n**L)

    al=ah=S
    aa=[]; bb=[]
    for p in range(M+1):
        if p:
            al=al*n//(p*p)
            ah=(ah*n+p*p-1)//(p*p)
        aa.append((al,0,ah-al))
        lo=al//(p+1)
        bb.append((lo,0,(ah+p)//(p+1)-lo))
    assert 2*n<(M+2)**2
    tail=(2*ah*n+(M+1)**2-1)//(M+1)**2

    total={j:0 for j in js}
    errors={j:0 for j in js}
    unit=one
    for h in range(H):
        z=rotate(unit,unit)
        t=scale(unit,t0)
        it=inv(t)
        w=root_power(z,(-n)%L)
        f,g=aa[-1],bb[-1]
        for p in range(M-1,-1,-1):
            f=add(rotate(f,z),aa[p])
            g=add(rotate(g,z),bb[p])
        f=add(f,(0,0,tail))
        g=mul(t,add(g,(0,0,tail)))
        prev,beta=one,mul(g,inv(f))
        ratio,old=f,one
        for j in range(1,js[-1]+1):
            det=mul(old,ratio)
            if j>=js[0]:
                x,y,r=rotate(sub(det,old),w)
                total[j]+=(1 if h==0 else 2)*x
                errors[j]+=(1 if h==0 else 2)*r
            if j<js[-1]:
                v=sub(one,mul(beta,beta))
                prev,beta=beta,sub(scale(mul(mul(it,beta),inv(v)),j),prev)
                ratio=mul(ratio,v)
                old=det
        unit=rotate(unit,step)

    den=S*L*n**n
    lo={j:(total[j]-errors[j])*fac*D//den-ceil((arc+alias)*D) for j in js}
    hi={j:-((-(total[j]+errors[j])*fac*D)//den)+ceil(arc*D) for j in js}
    assert all(0<lo[j]<=hi[j]<=D for j in js)
    A={j:occupation(n,j) for j in js}
    out=[]
    for k in ks:
        ra=Fraction(A[k]**2,A[k-1]*A[k+1])
        tl=Fraction(lo[k]**2,hi[k-1]*hi[k+1])
        th=Fraction(hi[k]**2,lo[k-1]*lo[k+1])
        l=[(x-1)*Q//1 for x in (ra,tl/ra,tl)]
        u=[(x-1)*Q//1 for x in (ra,th/ra,th)]
        assert l==u
        out.append((k,*l))
    print("band",n,ks[0],ks[-1],"cases",len(out),"occupation dips",sum(r[1]<0 for r in out),
          "R(v)>1",sum(r[2]>0 for r in out),"R(P)>1",sum(r[3]>0 for r in out),
          "R(P) strictly decreasing",all(a[3]>b[3] for a,b in zip(out,out[1:])),
          "seconds",round(monotonic()-start,1),flush=True)
    print("k, floors of 10^24 times (R(A)-1,R(v)-1,R(P)-1):",
          "min R(A)",min(out,key=lambda r:r[1]),"min R(P)",min(out,key=lambda r:r[3]),flush=True)
    if n==4096:
        print("integer mass certificate: j, floor(10^30 p_j)",
              [(j,lo[j]//10**18) for j in (117,118,119)
               if lo[j]//10**18==hi[j]//10**18],flush=True)

for m in (8,7,6,5):
    band(m)
```
