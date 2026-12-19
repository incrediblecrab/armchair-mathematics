```python
from collections import Counter
from ctypes import CDLL, POINTER, c_char_p, c_int, c_int64
from functools import cache
from math import comb, factorial, isqrt, prod
from pathlib import Path
from subprocess import run
from sys import byteorder
from tempfile import TemporaryDirectory
from time import monotonic
from zlib import compress, decompress

assert byteorder == "little"
start = monotonic()

@cache
def parts(n, cap=None):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(min(n,n if cap is None else cap),0,-1)
                 for p in parts(n-i,i))

@cache
def cells(p):
    return tuple((i,j,x-1-j,sum(y>j for y in p[i+1:]))
                 for i,x in enumerate(p) for j in range(x))

@cache
def vertical(p,k):
    if not k:
        return (p,)
    if len(p)<k:
        return ()
    j=p.count(p[0])
    return tuple(tuple(i for i in (p[0],)*(j-r)+(p[0]-1,)*r if i)+s
                 for r in range(min(k,j)+1) for s in vertical(p[j:],k-r))

def inter(big,old):
    return (len(old)<=len(big)<=len(old)+1 and
            all(big[i]>=x>=(big[i+1] if i+1<len(big) else 0)
                for i,x in enumerate(old)))

def pieri(old,new):
    C={j for i,x in enumerate(new)
       for j in range(old[i] if i<len(old) else 0,x)}
    f=Counter((k,0) for k in range(1,sum(new)-sum(old)+1))
    for p,s in ((old,1),(new,-1)):
        for i,j,a,l in cells(p):
            f[(a+1,l) if j in C else (a,l+1)]+=s
    return f

def fake(p):
    hooks=[a+l+1 for _,_,a,l in cells(p)]
    h=comb(sum(p),2)-sum(j-1 for j in hooks)
    v=[1]+[0]*h
    for j in range(1,sum(p)+1):
        for k in range(h,j-1,-1):
            v[k]-=v[k-j]
    for j in hooks:
        for k in range(j,h+1):
            v[k]+=v[k-j]
    return v

def freeze(D):
    return {p:compress(x.to_bytes((x.bit_length()+8)//8,'little',signed=True),1)
            for p,x in D.items() if x}

def thaw(x):
    return int.from_bytes(decompress(x),'little',signed=True) if isinstance(x,bytes) else x

class Engine:
    def __init__(self,n,filtered):
        self.n=n
        self.T=2*n+1
        self.J={}
        self.targets=tuple(p for p in parts(n) if not filtered or 3<=len(p)<=n-5)
        bound=(1<<n)*(1+isqrt(factorial(n)))
        assert bound<2**62 and bound*comb(4*n*n+comb(n,2)+n,n)<2**254

    def rows(self):
        for k in range(1,self.n+1):
            V={}
            for p in (self.targets if k==self.n else parts(k)):
                x=sum(v<<(64*self.T*j) for j,v in enumerate(fake(p)) if v)
                for i,j,_,_ in cells(p):
                    x=(x<<(64*self.T*i))-(x<<(64*(self.T*j+1)))
                V[p]=x
            self.J[k,]=freeze(V)

    def product(self,old,r):
        A=[{p:thaw(x) for p,x in self.J[old].items()}]
        m=sum(old)
        for h in range(1,r+1):
            D={}
            ps=self.targets if m+h==self.n else parts(m+h)
            for k in range(1,h+1):
                prev=A[h-k]
                s=64*((h-k)*self.T+k)
                shifts=[64*self.T*j for j in range(h-k+1,h)]
                for p in ps:
                    x=sum(prev.get(z,0) for z in vertical(p,k))
                    if x:
                        x-=x<<s
                        for j in shifts:
                            x-=x<<j
                        D[p]=D.get(p,0)+(x if k&1 else -x)
            A.append(D)
        return A[-1]

    @cache
    def layout(self,p):
        Q=sum(comb(x,2) for x in p)
        R=sum((i+1)*x for i,x in enumerate(p))
        L=self.T*Q+R+1
        return Q,R,L,int.from_bytes((b'\x00'*7+b'\x80')*L,'little')

    def solve(self,mu,earlier):
        old=mu[:-1]
        pivot=pieri(old,mu)
        terms=[(1,Counter(),self.product(old,mu[-1]))]
        terms.extend((-1,pieri(old,p),self.J[p]) for p in earlier if inter(p,old))
        den=Counter()
        for _,f,_ in terms:
            f.subtract(pivot)
            for z,k in f.items():
                if -k>den[z]:
                    den[z]=-k
        _,_,L,_=self.layout(mu)
        bits=64*L
        mod=1<<bits
        mask=mod-1
        out={}
        for sign,f,V in terms:
            f.update(den)
            shifts=sorted(64*(self.T*a+b) for (a,b),e in f.items() for _ in range(e)
                          if 64*(self.T*a+b)<bits)
            for p,x in V.items():
                x=thaw(x)&mask
                for s in shifts:
                    x=(x-(x<<s))&mask
                out[p]=out.get(p,0)+sign*x
        shifts=[]
        for (a,b),e in den.items():
            s=64*(self.T*a+b)
            while s<bits:
                shifts.extend([s]*e)
                s*=2
        for p,x in out.items():
            x &= mask
            for s in shifts:
                x=(x+(x<<s))&mask
            out[p]=x-mod if x>=mod//2 else x
        return {p:x for p,x in out.items() if x}

@cache
def chi(p,rho):
    if not rho:
        return int(not p)
    beta=tuple(x+len(p)-1-i for i,x in enumerate(p))
    ans=0
    for b in beta:
        y=b-rho[0]
        if y>=0 and y not in beta:
            v=sorted((set(beta)-{b})|{y},reverse=True)
            nu=tuple(x for i,z in enumerate(v) if (x:=z+i+1-len(v)))
            ans+=(-1)**sum(y<z<b for z in beta)*chi(nu,rho[1:])
    return ans

def gram_generic(E,n,order):
    # A single *injective* evaluation now checks the full generic polynomials:
    # q=B^T,t=B. Both candidate and genuine J have bounded balanced B-digits.
    # At this positive real point (2.1) is positive definite.
    B=1<<64
    q=B**E.T
    ps=parts(n)[::-1]
    M=[[chi(p,r) for r in ps] for p in ps]
    scale=factorial(n)*prod(B**j-1 for j in range(1,n+1))
    weights=[]
    for r in ps:
        z=prod(k**m*factorial(m) for k,m in Counter(r).items())
        D=z*prod(B**j-1 for j in r)
        a,b=divmod(scale,D)
        assert not b
        weights.append(a*prod(q**j-1 for j in r))
    for mu in order:
        row=[thaw(E.J[mu].get(p,0)) for p in ps]
        i=ps.index(mu)
        assert not any(row[i+1:])
        assert row[i]==prod(1-q**a*B**(l+1) for _,_,a,l in cells(mu))
        u=[w*sum(row[j]*M[j][k] for j in range(i+1)) for k,w in enumerate(weights)]
        assert all(not sum(x*y for x,y in zip(u,M[j])) for j in range(i)),mu
    return len(order)*len(ps)

G=Engine(10,False)
G.rows()
checks=0
for n in range(1,11):
    earlier=[(n,)]
    for p in sorted((p for p in parts(n) if 2<=len(p)<=3),
                    key=lambda p:(p[2] if len(p)==3 else 0,p[1])):
        G.J[p]=freeze(G.solve(p,earlier))
        earlier.append(p)
    checks+=gram_generic(G,n,earlier)
print("Schur coordinates checked against (2.1) at an injective evaluation, n<=10:",
      checks,"seconds",round(monotonic()-start,1),flush=True)
G.J.clear()
G.layout.cache_clear()

src=r'''
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 U;
typedef struct {U lo,hi;} Z;
int scan(const char *raw,int L,int T,int Q,int R,int n,int first,
         uint64_t singular,int64_t *stat) {
    int a[L],b[L],nz=0;
    int64_t v[L];
    for(int s=0;s<L;s++){
        uint64_t z; memcpy(&z,raw+8*s,8); z^=UINT64_C(1)<<63;
        if(z){
            a[nz]=s/T;b[nz]=s%T;v[nz]=(int64_t)z;
            if(a[nz]>Q || b[nz]>R)return -2;
            nz++;
        }
    }
    for(int d=first;d<=2*n;d++){
        int offset=d*R,top=Q+offset,sing=(singular>>d)&1;
        int64_t f[top+1]; memset(f,0,sizeof f);
        for(int k=0;k<nz;k++)f[offset+a[k]-d*b[k]]+=v[k];
        int l=0,h=top;
        while(l<=h && f[l]==0)l++;
        if(l>h){stat[0]++;stat[3]+=sing;continue;}
        while(f[h]==0)h--;
        if(l+h!=top || h-l<n)return -1;
        for(int j=l;2*j<=l+h;j++)
            if(f[j]!=((n&1)?-f[l+h-j]:f[l+h-j]))return -1;
        int deg=h-l-n,m=deg/2;
        Z z[m+1];
        for(int j=0;j<=m;j++){
            int64_t x=(n&1)?-f[l+j]:f[l+j];
            z[j]=(Z){(U)x,x<0?(U)-1:0};
        }
        int easy=0;
        for(int pass=0;pass<n;pass++){
            U lo=0,hi=0,neg=0;
            for(int j=0;j<=m;j++){
                U x=lo+z[j].lo;
                hi+=z[j].hi+(x<lo);lo=x;
                z[j]=(Z){lo,hi};neg|=hi;
            }
            if(!(neg>>127) && pass+1<n){easy=1;break;}
        }
        stat[1]++;stat[4]+=sing;
        if(easy){stat[2]+=deg+1;continue;}
        for(int j=0;j<=m;j++){
            if(z[j].hi>>127){stat[5]=d;stat[6]=l+j-offset;return 1;}
            if(z[j].lo||z[j].hi)stat[2]+=(2*j==deg?1:2);
        }
    }
    return 0;
}
'''

def scan_shape(E,mu,V,native):
    n=E.n
    Q,R,L,bias=E.layout(mu)
    f=pieri(mu[:-1],mu)
    singular=sum(1<<d for d in range(1,2*n+1)
                 if sum(e for (a,b),e in f.items() if a==d*b)>0)
    stat=(c_int64*7)()
    for p in E.targets:
        h=len(p)
        first=max((x+h-i-1)//(h-i) for i,x in enumerate(mu))
        x=V.get(p,0)
        if not x:
            stat[0]+=2*n-first+1
            stat[3]+=(singular>>first).bit_count()
            continue
        raw=(x+bias).to_bytes(L*8,'little')
        ret=native(raw,L,E.T,Q,R,n,first,singular,stat)
        if ret<0:
            raise ArithmeticError((ret,mu,p))
        if ret==1:
            d,j=stat[5:7]
            terms=[(s//E.T,s%E.T,v) for s in range(L)
                   if (v:=int.from_bytes(raw[8*s:8*s+8],'little')-2**63)]
            coef=(-1)**n*sum(v*comb(j-a+d*b+n-1,n-1)
                              for a,b,v in terms if j>=a-d*b)
            assert coef<0
            print("NEGATIVE mu,lambda,d,Laurent exponent,coefficient:",
                  mu,p,d,j,coef,"generic numerator",terms,flush=True)
            raise SystemExit
    return stat[:5]

def experiment(n,native):
    E=Engine(n,True)
    E.rows()
    for m in range(n-n//3,n+1):
        earlier=[(m,)]
        for b in range(1,m//2+1):
            mu=(m-b,b)
            E.J[mu]=freeze(E.solve(mu,earlier))
            earlier.append(mu)
    for p in list(E.J):
        if len(p)==1 and sum(p)!=n:
            del E.J[p]
    total=[0]*5
    for c in range(1,n//3+1):
        sub=[0]*5
        for b in range(c,(n-c)//2+1):
            mu=(n-b-c,b,c)
            V=E.solve(mu,earlier)
            E.J[mu]=freeze(V)
            earlier.append(mu)
            sub=[x+y for x,y in zip(sub,scan_shape(E,mu,V,native))]
        total=[x+y for x,y in zip(total,sub)]
        print("n,c",n,c,"zero,nonzero,positive powers,pivot-zero null,pivot-zero nonnull",
              sub,"elapsed",round(monotonic()-start,1),flush=True)
    E.layout.cache_clear()
    return total

from ctypes import c_uint64
with TemporaryDirectory(prefix="pieri_check_") as tmp:
    root=Path(tmp)
    (root/"scan.c").write_text(src)
    run(["cc","-O3","-std=c99","-fPIC","-shared",str(root/"scan.c"),
         "-o",str(root/"scan.so")],check=True)
    native=CDLL(str(root/"scan.so")).scan
    native.argtypes=[c_char_p]+[c_int]*6+[c_uint64,POINTER(c_int64)]
    native.restype=c_int
    twelve=experiment(12,native)
    assert twelve[:3]==[3847,12110,2863733],twelve
    twenty=experiment(20,native)
    print("TOTAL 20",twenty,flush=True)
    previous=[(3847,12110,2863733),(6210,22376,6204337),
              (9934,39569,12750419),(16950,68497,25460446),
              (24276,111519,47111734),(174801,897209,497741896)]
    counts=list(map(sum,zip(*previous,twenty[:3])))
    expected=sum(2*n+1-max((x+len(p)-i-1)//(len(p)-i) for i,x in enumerate(mu))
                 for n in range(12,21) for mu in parts(n) if len(mu)==3
                 for p in parts(n) if 3<=len(p)<=n-5)
    assert expected==sum(counts[:2]),(expected,counts)
    print("ALL n=12..20: eligible triples",expected,
          "zero,nonzero,positive powers",counts,flush=True)
```
