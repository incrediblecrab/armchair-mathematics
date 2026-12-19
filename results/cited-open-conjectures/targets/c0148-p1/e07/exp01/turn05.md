```python
from collections import Counter
from ctypes import CDLL, POINTER, c_char_p, c_int, c_int64
from functools import cache
from itertools import accumulate
from math import comb, factorial, isqrt
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from zlib import compress, decompress

src = r'''
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 U;
typedef struct {U lo,hi;} Z;
int scan(const char *raw,int L,int T,int Q,int R,int n,int first,int64_t *stat) {
    int a[L],b[L],nz=0;
    int64_t v[L];
    for(int s=0;s<L;s++){
        uint64_t z; memcpy(&z,raw+8*s,8); z^=UINT64_C(1)<<63;
        if(z) {
            a[nz]=s/T;b[nz]=s%T;v[nz]=(int64_t)z;
            if(a[nz]>Q || b[nz]>R)return -2;
            nz++;
        }
    }
    for(int d=first;d<=2*n;d++){
        int offset=d*R, top=Q+offset;
        int64_t f[top+1]; memset(f,0,sizeof f);
        for(int k=0;k<nz;k++)f[offset+a[k]-d*b[k]]+=v[k];
        int l=0,h=top;
        while(l<=h && f[l]==0)l++;
        if(l>h){stat[0]++;continue;}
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
        stat[1]++;
        if(easy){stat[2]+=deg+1;continue;}
        for(int j=0;j<=m;j++){
            if(z[j].hi>>127){stat[3]=d;stat[4]=l+j-offset;return 1;}
            if(z[j].lo||z[j].hi)stat[2]+=(2*j==deg?1:2);
        }
    }
    return 0;
}
'''

@cache
def parts(n,cap=None):
    if not n:return ((),)
    return tuple((i,)+p for i in range(min(n,n if cap is None else cap),0,-1)
                 for p in parts(n-i,i))

@cache
def cells(p):
    return tuple((i,j,x-1-j,sum(y>j for y in p[i+1:]))
                 for i,x in enumerate(p) for j in range(x))

@cache
def vertical(p,k):
    if not k:return (p,)
    if len(p)<k:return ()
    j=p.count(p[0])
    return tuple(tuple(i for i in (p[0],)*(j-r)+(p[0]-1,)*r if i)+s
                 for r in range(min(k,j)+1) for s in vertical(p[j:],k-r))

def inter(big,old):
    return (len(old)<=len(big)<=len(old)+1 and
            all(big[i]>=x>=(big[i+1] if i+1<len(big) else 0) for i,x in enumerate(old)))

def pieri(old,new):
    C={j for i,x in enumerate(new) for j in range(old[i] if i<len(old) else 0,x)}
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
        for k in range(h,j-1,-1):v[k]-=v[k-j]
    for j in hooks:
        for k in range(j,h+1):v[k]+=v[k-j]
    return v

def freeze(D):
    return {p:compress(x.to_bytes((x.bit_length()+8)//8,'little',signed=True),1)
            for p,x in D.items() if x}

def thaw(x):
    return int.from_bytes(decompress(x),'little',signed=True) if isinstance(x,bytes) else x

def expand(raw,T):
    return [(i//T,i%T,v) for i in range(len(raw)//8)
            if (v:=int.from_bytes(raw[8*i:8*i+8],'little')-2**63)]

def singular_example(mu,p,d,raw,T):
    n=sum(mu)
    pivot_order=sum(e for (a,b),e in pieri(mu[:-1],mu).items() if a==d*b)
    assert pivot_order>0
    f=Counter()
    for a,b,v in expand(raw,T):f[a-d*b]+=v
    exps=[j for j in f if f[j]]
    lo=min(exps)
    z=[f[i] for i in range(lo,max(exps)+1)]
    v=z[:]
    for _ in range(n):
        v=list(accumulate(v))
        assert v.pop()==0
    if n%2:v=[-x for x in v]
    assert min(v)>=0 and v==v[::-1]
    widths=[]
    if all(x%z[0]==0 for x in z):
        h=[x//z[0] for x in z]
        while len(h)>1:
            r=next(i for i in range(1,len(h)) if h[i])
            if h[r]>=0:break
            y=h[:]
            for i in range(r,len(y)):y[i]+=y[i-r]
            if any(y[-r:]):break
            widths.append(r)
            h=y[:-r]
        if h!=[1] or len(widths)!=n:widths=[]
    if widths:
        check=[v[0]]
        for r in widths:
            h=[0]*(len(check)+r-1)
            for i,x in enumerate(check):
                for j in range(r):h[i+j]+=x
            check=h
        assert check==v
    print("SINGULAR PIVOT benchmark: mu,lambda,d",mu,p,d,
          "pivot zero order",pivot_order,"Laurent minimum",lo,
          "leading coefficient",v[0],"degree span",len(v)-1,
          "product q-integer widths (if exact)",widths,
          "central coefficient",v[(len(v)-1)//2],flush=True)

class Engine:
    def __init__(self,n):
        self.n=n;self.T=2*n+1;self.J={}
        self.targets=tuple(p for p in parts(n) if 3<=len(p)<=n-5)
        self.targetset=set(self.targets)
        # From (2.3),(2.4) and Haiman positivity: the generic coefficient
        # l1 norm is <= 2^n f^lambda <= 2^n sqrt(n!). Signed digits and
        # all specialized numerator sums therefore fit in int64_t.
        bound=(1<<n)*(1+isqrt(factorial(n)))
        assert bound<2**62
        assert bound*comb(4*n*n+comb(n,2)+n,n)<2**254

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
                        for j in shifts:x-=x<<j
                        D[p]=D.get(p,0)+(x if k&1 else -x)
            A.append(D)
        return A[-1]

    @cache
    def layout(self,p):
        Q=sum(comb(x,2) for x in p);R=sum((i+1)*x for i,x in enumerate(p))
        L=self.T*Q+R+1
        return Q,R,L,int.from_bytes((b'\x00'*7+b'\x80')*L,'little')

    def solve(self,mu,earlier):
        old=mu[:-1];r=mu[-1];pivot=pieri(old,mu)
        terms=[(1,Counter(),self.product(old,r))]
        terms.extend((-1,pieri(old,p),self.J[p]) for p in earlier if inter(p,old))
        den=Counter()
        for _,f,_ in terms:
            f.subtract(pivot)
            for z,k in f.items():
                if -k>den[z]:den[z]=-k
        _,_,L,_=self.layout(mu)
        bits=64*L;mod=1<<bits;mask=mod-1
        out={}
        for sign,f,V in terms:
            f.update(den)
            shifts=sorted(64*(self.T*a+b) for (a,b),e in f.items() for _ in range(e)
                          if 64*(self.T*a+b)<bits)
            for p,x in V.items():
                x=thaw(x)&mask
                for s in shifts:x=(x-(x<<s))&mask
                out[p]=out.get(p,0)+sign*x
        shifts=[]
        for (a,b),e in den.items():
            s=64*(self.T*a+b)
            while s<bits:
                shifts.extend([s]*e);s*=2
        for p,x in out.items():
            x &= mask
            for s in shifts:x=(x+(x<<s))&mask
            out[p]=x-mod if x>=mod//2 else x
        return {p:x for p,x in out.items() if x}

    def scan(self,mu,V):
        n=self.n;Q,R,L,bias=self.layout(mu);stat=(c_int64*5)()
        for p in self.targets:
            h=len(p)
            first=max((x+h-i-1)//(h-i) for i,x in enumerate(mu))
            x=V.get(p,0)
            if not x:
                stat[0]+=2*n-first+1
                continue
            raw=(x+bias).to_bytes(L*8,'little')
            if mu==(9,7,1) and p==(9,6,2):
                singular_example(mu,p,9,raw,self.T)
            ret=native(raw,L,self.T,Q,R,n,first,stat)
            if ret<0:raise ArithmeticError((ret,mu,p))
            if ret==1:
                d,j=stat[3:5]
                terms=expand(raw,self.T)
                coef=(-1)**n*sum(u*comb(j-a+d*b+n-1,n-1) for a,b,u in terms if j>=a-d*b)
                assert coef<0
                print("NEGATIVE",mu,p,"d",d,"q degree",j,"coefficient",coef,"generic",terms,flush=True)
                raise SystemExit
        return tuple(stat[:3])

    def experiment(self):
        n=self.n;self.rows()
        for m in range(n-n//3,n+1):
            earlier=[(m,)]
            for b in range(1,m//2+1):
                mu=(m-b,b)
                self.J[mu]=freeze(self.solve(mu,earlier))
                earlier.append(mu)
        for p in list(self.J):
            if len(p)==1 and sum(p)!=n:del self.J[p]
        counts=[0,0,0]
        for c in range(1,n//3+1):
            subtotal=[0,0,0]
            for b in range(c,(n-c)//2+1):
                mu=(n-b-c,b,c)
                V=self.solve(mu,earlier)
                self.J[mu]=freeze(V);earlier.append(mu)
                for i,h in enumerate(self.scan(mu,V)):subtotal[i]+=h
            for i,h in enumerate(subtotal):counts[i]+=h
            print("n,c",n,c,"zero,nonzero,positive powers",subtotal,
                  "elapsed",round(monotonic()-start,1),flush=True)
        return counts

start=monotonic()
with TemporaryDirectory(prefix="pieri_native_") as tmp:
    root=Path(tmp)
    (root/"scan.c").write_text(src)
    run(["cc","-O3","-std=c99","-fPIC","-shared",str(root/"scan.c"),"-o",str(root/"scan.so")],check=True)
    native=CDLL(str(root/"scan.so")).scan
    native.argtypes=[c_char_p]+[c_int]*6+[POINTER(c_int64)]
    native.restype=c_int
    totals=[0,0,0]
    for n in (17,18,19,20):
        tick=monotonic()
        E=Engine(n)
        counts=E.experiment()
        totals=[x+y for x,y in zip(totals,counts)]
        print("TOTAL",n,counts,"CUMULATIVE from 17",totals,flush=True)
        E.J.clear()
        E.layout.cache_clear()
        if n<20 and monotonic()-start+2.4*(monotonic()-tick)>285:
            print("Next size needs a separate run:",n+1,flush=True)
            break
```
