```python
from collections import defaultdict
from functools import cache
from itertools import permutations

def mul(f,g):
    out=defaultdict(int)
    for (a,b,i),x in f.items():
        for (c,d,j),y in g.items():
            out[a+c,b+d,i+j]+=x*y
    return {k:v for k,v in out.items() if v}

def ct(f):
    return {k:v for k,v in f.items() if k[:2]==(0,0)}

roots=list(permutations((1,0,-1)))
H={(0,0,0):1}
L={(a,b,0):1 for a,b,_ in roots}
for a,b,_ in roots:
    for j in (0,1):
        H=mul(H,{(0,0,0):1,(a,b,j):-1})
HL=mul(H,L)
K=defaultdict(int,mul(ct(H),HL))
for k,v in mul(ct(HL),H).items():
    K[k]-=v
K={k:v for k,v in K.items() if v}
D=[ct(mul(K,L)).get((0,0,i),0) for i in range(13)]
orb=defaultdict(lambda:[0]*13)
for (a,b,i),v in K.items():
    orb[tuple(sorted((-a,-b,a+b),reverse=True))][i]+=v

def edge_test(s):
    cap=5*s+9
    bound=sum(map(abs,K.values()))*(s+1)*2**(4*s)
    bits=8*((bound.bit_length()+8)//8)
    base=1<<bits
    assert 2*bound<base
    mask=(1<<(bits*(cap+1)))-1

    @cache
    def G(n,r):
        if r>n-r:
            return G(n,n-r)
        if r==0:
            return 1
        return (G(n-1,r)+(G(n-1,r-1)<<(bits*(n-r))))&mask

    forward=backward=0
    for (w,u,v),ker in orb.items():
        Q=(w*w+u*u+v*v)//2
        k=sum(c<<(bits*d) for d,c in enumerate(ker))
        if not k:
            continue
        assert ker==ker[::-1]
        f=b=0
        for p in range(s-max(w,-v)+1):
            t=G(s,p+w)*G(s,p)&mask
            t=t*G(2*s-w-2*p,s+u-p)&mask
            f+=t
            shift=Q+p*(p+w)
            if shift<=cap:
                b+=t<<(bits*shift)
        forward=(forward+k*f)&mask
        backward=(backward+k*b)&mask
    G.cache_clear()

    def decode(v):
        a=[]
        for i in range(cap+1):
            c=v%base
            if 2*c>=base:
                c-=base
            assert abs(c)<=bound
            a.append(c)
            v=(v-c)//base
        return a

    def normalized(v,start):
        a=decode(v)
        assert not any(a[:start]) and a[start]==D[0]
        a=a[start:]
        for i,x in enumerate(a):
            y=x-sum(D[j]*a[i-j] for j in range(1,min(12,i)+1))
            a[i],rem=divmod(y,D[0])
            assert not rem
        for i,row in enumerate((3,)*(s-1)+(2,1),1):
            for j in range(1,row+1):
                n=2*(row-j)+s+2-j-i+1
                for d in range(len(a)-1,n-1,-1):
                    a[d]-=a[d-n]
        for n in range(1,3*s+1):
            for d in range(n,len(a)):
                a[d]+=a[d-n]
        return a

    low=normalized(forward,2*s-2)
    high=normalized(backward,1)
    lin=[-sum(i>=j for j in (0,3,6)) for i in range(len(high))]
    U=[3,2,-3,3,1,-2,3,1,-2,1,1,0,0,1]
    quad=U+[0]*(len(high)-len(U))
    for j in (1,1,2):
        pass
    # Denominator (1-z)^2(1+z)=(1-z)(1-z^2).
    for j in (1,2):
        for i in range(j,len(quad)):
            quad[i]+=quad[i-j]
    high_res=[x-(i==0)-(lin[i-s] if i>=s else 0)
              -(quad[i-2*s] if i>=2*s else 0) for i,x in enumerate(high)]
    low_res=[x-(i==0)+(i==1) for i,x in enumerate(low)]
    hi=next(i for i,v in enumerate(high_res) if v)
    lo=next(i for i,v in enumerate(low_res) if v)
    print("s",s,"low ratio first departure from 1-z:",lo,low_res[lo:lo+8],
          "high first cubic residual:",hi,high_res[hi:hi+4],flush=True)

for s in (3,4,5,6,8,12,16,24,32,48,64):
    edge_test(s)
```
