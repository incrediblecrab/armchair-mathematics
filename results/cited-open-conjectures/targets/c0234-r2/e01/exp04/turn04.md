```python
import ctypes as ct
import itertools
import random
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

# Spectral coordinates for the SAME unrestricted cycle-matching equations.
# X=z^2. Let G(X) be the path continuant on vertices 1,...,n-1,
# and z*f(X) the continuant on 2,...,n-1. For a solution, h=c_n*f
# satisfies X*h^2-X^(m+1)*h-T = 0 mod G, T=prod(c_i), m=(n-1)/2.
# Sample G with small irreducible factors so that many h can be tested
# together by CRT. This is a witness search, NOT an exhaustive count.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def add(a,b,s=1):
    return trim([((a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0))%5
                 for i in range(max(len(a),len(b)))])

def scale(a,s):
    return trim([x*s%5 for x in a])

def mul(a,b):
    if not a or not b:
        return []
    v=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return trim([x%5 for x in v])

def divrem(a,b):
    assert b[-1]==1
    a=a[:]
    q=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b)
        s=q[k]=a[-1]
        for j,x in enumerate(b):
            a[k+j]=(a[k+j]-s*x)%5
        trim(a)
    return q,a

def rem(a,b):
    return divrem(a,b)[1]

def power(a,k,p):
    r=[1]
    while k:
        if k&1:
            r=rem(mul(r,a),p)
        a=rem(mul(a,a),p)
        k//=2
    return r

fields=[]
for d in (1,2,3):
    for v in itertools.product(range(5),repeat=d):
        p=list(v)+[1]
        if not v[0] or any(not rem(p,b) for b,_,_ in fields if 2*(len(b)-1)<=d):
            continue
        squares={}
        for w in itertools.product(range(5),repeat=d):
            a=trim(list(w))
            squares[tuple(rem(mul(a,a),p))]=a
        fields.append((p,squares,power([0,1],5**d-2,p)))

def pools(n,T):
    m=(n-1)//2
    pool=[[] for _ in range(4)]
    for p,squares,ix in fields:
        x=power([0,1],m,p)
        D=add(rem(mul(x,x),p),ix,4*T)
        rt=squares.get(tuple(D))
        if rt:  # two distinct roots
            lo=scale(add(x,rt),3)
            hi=scale(add(x,rt,-1),3)
            pool[len(p)-1].append((p,lo,add(hi,lo,-1)))
    counts=[(i,j,(m-i-2*j)//3) for i in range(len(pool[1])+1)
            for j in range(len(pool[2])+1)
            if (m-i-2*j)%3==0 and 0<=(m-i-2*j)//3<=len(pool[3])]
    counts.sort(key=sum,reverse=True)
    return pool,counts

def crt(n,factors):
    G=[1]
    for p,_,_ in factors:
        G=mul(G,p)
    base=[]
    shifts=[]
    for p,lo,diff in factors:
        g,r=divrem(G,p)
        assert not r
        inv=power(rem(g,p),5**(len(p)-1)-2,p)
        base=add(base,mul(g,rem(mul(inv,lo),p)))
        shifts.append(mul(g,rem(mul(inv,diff),p)))
    return [G,base]+shifts

# Each bit-plane stores all positions of one polynomial coefficient value.
# Enumerate the CRT choices in Gray order and invert the continuant recurrence.
cpp=r"""
#include <cstdint>
#include <cassert>
using U=uint64_t;
struct B {U a[5];};
const int inv[5]={0,1,3,2,4};
B plus(const B&x,const B&y){
    B z;
    for(int k=1;k<=4;k++)
        z.a[k]=(x.a[0]&y.a[k])|(x.a[1]&y.a[(k+4)%5])|
               (x.a[2]&y.a[(k+3)%5])|(x.a[3]&y.a[(k+2)%5])|(x.a[4]&y.a[(k+1)%5]);
    z.a[0]=~(z.a[1]|z.a[2]|z.a[3]|z.a[4]);return z;
}
B times(const B&x,int s){
    B y;y.a[0]=x.a[0];for(int i=1;i<=4;i++)y.a[(s*i)%5]=x.a[i];return y;
}
B shift(B x){
    for(int i=0;i<5;i++)x.a[i]<<=1;x.a[0]|=1;return x;
}
int coeff(const B&x,int d){
    U b=U(1)<<d;
    if(x.a[0]&b)return 0;
    if(x.a[1]&b)return 1;if(x.a[2]&b)return 2;if(x.a[3]&b)return 3;return 4;
}
extern "C" U search(int m,int t,int r,const B *v,int *out){
    assert(m<63 && r<40);
    B h=v[1],neg[40];for(int j=0;j<r;j++)neg[j]=times(v[2+j],4);
    U lim=U(1)<<r;
    for(U it=0;it<lim;it++){
        if(it){
            int j=__builtin_ctzll(it);
            h=plus(h,((it>>(j+1))&1)?neg[j]:v[2+j]);
        }
        int cn=coeff(h,m-1);if(!cn)continue;
        B a=v[0],b=times(h,inv[cn]);
        int c[128],k=0,prod=cn;
        for(int s=2*m;s>=2;s--){
            B v1=(s&1)?b:shift(b);
            B u=plus(a,times(v1,4));
            int w=coeff(u,(s-2)/2);if(!w)break;
            c[k++]=w;prod=prod*w%5;a=b;b=times(u,inv[w]);
        }
        if(k!=2*m-1)continue;
        c[k++]=t*inv[prod]%5;c[k++]=cn;
        for(int j=0;j<k;j++)out[j]=c[j]*inv[cn]%5;
        return it+1;
    }
    out[0]=0;return lim;
}
"""

def exact_check(c):
    n=len(c); k=2*n-4; m=(n-1)//2
    def path(e):
        a=b=[1]
        for x in e:
            a,b=b,add(b,[0]+a,x)
        return b
    assert add(path(c[:-1]),[0]+path(c[1:-2]),c[-1])==[1]
    w=[1]
    for a in c[:-1]:
        w.append(pow(a*w[-1]%5,-1,5))
    t=pow(c[-1]*w[0]*w[-1]%5,-1,5)
    eps=w+[a*(t if i%2==0 else pow(t,-1,5))%5 for i,a in enumerate(w)]
    zero=(0,)*(k+1); l=r=zero; L=set(); R=set()
    for u,v in zip(eps[::2],eps[1::2]):
        L.add(tuple(l));R.add(tuple(r))
        x=(l[0]+u)%5
        l=[x]+[0]*k
        for i in range(2,k+1):
            l[i]=((r[0]*l[i-2] if i%4>=2 else x*r[i-2])-r[i])%5
            if i==2:l[1]=l[2]
        y=(r[0]+v)%5
        r=[y]+[0]*k
        for i in range(2,k+1):
            r[i]=((y*l[i-2] if i%4>=2 else x*r[i-2])-l[i])%5
    assert tuple(l)==tuple(r)==zero and len(L)==len(R)==n
    return ''.join(map(str,eps))

for word in ("11222111132414121","1231111111441422311","11112213211114343244233"):
    print("prior n",len(word),"verified increments",exact_check(list(map(int,word))),flush=True)

with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"s.cpp").write_text(cpp)
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(p/"s.cpp"),"-o",str(p/"s.so")],check=True)
    lib=ct.CDLL(str(p/"s.so")); S=lib.search
    S.restype=ct.c_uint64
    S.argtypes=[ct.c_int,ct.c_int,ct.c_int,ct.POINTER(ct.c_uint64),ct.POINTER(ct.c_int)]
    deadline=time.monotonic()+248
    for n in (29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113):
        if time.monotonic()>deadline: break
        m=(n-1)//2; rng=random.Random(5081+n)
        opts=[pools(n,T) for T in (1,2,3,4)]
        tried=0; seen=set(); found=False
        for rep in range(25000):
            if time.monotonic()>deadline: break
            T=rng.randrange(1,5); pool,counts=opts[T-1]
            if not counts: continue
            sizes=rng.choice(counts[:3])
            fs=[f for j,t in enumerate(sizes,1) for f in rng.sample(pool[j],t)]
            key=T,tuple(sorted(tuple(f[0]) for f in fs))
            if key in seen:continue
            seen.add(key)
            planes=[]
            for poly in crt(n,fs):
                mask=[0]*5
                for j,a in enumerate(poly):mask[a]|=1<<j
                mask[0]=((1<<64)-1)^(mask[1]|mask[2]|mask[3]|mask[4])
                planes.extend(mask)
            buf=(ct.c_uint64*len(planes))(*planes); out=(ct.c_int*n)()
            tried+=S(m,T,len(fs),buf,out)
            if out[0]:
                c=list(out); inc=exact_check(c)
                print("n",n,"CRT candidates tested",tried,"c",''.join(map(str,c)),
                      "Eq(1) verified; increments",inc,flush=True)
                found=True;break
        if not found:
            print("n",n,"no witness in sampled CRT candidates",tried,
                  "(not a nonexistence certificate)",flush=True)
```
