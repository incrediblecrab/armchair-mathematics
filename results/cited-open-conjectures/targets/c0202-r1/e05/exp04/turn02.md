```python
from pathlib import Path
import tempfile, subprocess, shutil, sys

work = Path(tempfile.mkdtemp(prefix="dd-extrema-", dir=".")).resolve()
cpp = work / "extrema.cpp"
cpp.write_text(r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
using U = uint64_t;
static U mask(int k) { return (U(1)<<k)-1; }
static U gray(U r) { return r^(r>>1); }
static U inv(U x) {
    x^=x>>1; x^=x>>2; x^=x>>4; x^=x>>8; x^=x>>16; return x^(x>>32);
}
extern "C" U minimum(U x, int n) {
    U m=mask(n), best=inv(x);
    for(int j=1;j<n;j++) {
        x=((x<<1)&m)|(x>>(n-1));
        best=std::min(best,inv(x));
    }
    return best;
}
// tr is the safe-prefix automaton on the raw word, with -1 for a forbidden factor.
static bool closes(int tr[][2], int n, int k, U u) {
    U S=U(1)<<k;
    for(int i=0;i<n;i++) {
        U T=0;
        int b=i<n-k ? -1 : int((u>>(n-1-i))&1);
        for(U v=S;v;v&=v-1) {
            int s=__builtin_ctzll(v);
            for(int c=0;c<2;c++) if((b<0||b==c)&&tr[s][c]>=0)
                T|=U(1)<<tr[s][c];
        }
        if(!T) return false;
        if(i<n-k && S==T) i=n-k-1;
        S=T;
    }
    assert(S==(U(1)<<k));
    return true;
}
static bool occupied(int n, int k, U p) {
    for(int j=1;j<k;j++) {
        U m=mask(k-j), t=p&m;
        if((p>>(k-j))&1) t^=m;
        if(t<(p>>j)) return false;
    }
    int z=n-k;
    U u=gray(p), lo=p<<z, r=inv((u<<z)|mask(z)), m=mask(n);
    bool ok=true;
    for(int j=1;j<n;j++) {
        r=(((r<<1)&m)^((r>>(n-1))?m-1:0))|(r&1);
        if(r<lo) { ok=false; break; }
    }
    if(ok || !z) return ok;
    int f[64]={}, tr[64][2];
    auto bit=[&](int i) {return int((u>>(k-1-i))&1);};
    for(int i=1;i<k;i++) {
        int j=f[i]; while(j && bit(i)!=bit(j)) j=f[j];
        f[i+1]=j+(bit(i)==bit(j));
    }
    for(int i=0;i<=k;i++) for(int b=0;b<2;b++) {
        int t=i?tr[f[i]][b]:0;
        if(t<0 || (i<k && bit(i)!=b && ((p>>(k-1-i))&1))) t=-1;
        else if(i<k && bit(i)==b) t=i+1;
        tr[i][b]=t;
    }
    return closes(tr,n,k,u);
}
// Independent exclusion checker: calculate the rank of the raw suffix directly.
// If this fails to exclude, build transitions by literal suffix matching, and
// propagate allowable states BACKWARDS from the required final match of u.
static int exclusion(int n,int k,U p) {
    U u=gray(p);
    for(int j=1;j<k;j++)
        if(inv(u&mask(k-j))<(p>>j)) return j;
    int tr[64][2];
    for(int s=0;s<=k;s++) for(int b=0;b<2;b++) {
        U t=((u>>(k-s))<<1)|b;
        int dest=0;
        for(int h=1;h<=std::min(k,s+1);h++) {
            U diff=(t&mask(h))^(u>>(k-h));
            if(diff==1 && ((p>>(k-h))&1)) {dest=-1;break;}
            if(!diff) dest=h;
        }
        tr[s][b]=dest;
    }
    U T=U(1)<<k;
    for(int j=0;j<n && T;j++) {
        U prev=0;
        int b=j<k?int((u>>j)&1):-1;
        for(int s=0;s<=k;s++) for(int c=0;c<2;c++)
            if((b<0||b==c)&&tr[s][c]>=0&&((T>>tr[s][c])&1))
                prev|=U(1)<<s;
        if(j>=k && prev==T) break;
        T=prev;
    }
    assert(!(T&(U(1)<<k)));
    return 0;
}
extern "C" int query(int n,U C,U *ans,unsigned char *cert) {
    int z=__builtin_ctzll(C), init=n-z, used=0;
    for(int left=1;left>=0;left--) {
        U p=(C>>z)-left;
        for(int k=init+1;k<=n;k++) {
            U t=2*p+left;
            p=occupied(n,k,t)?t:t^1;
        }
        ans[1-left]=p;
        assert(p>0 && p<(U(1)<<(n-1)) && minimum(gray(p),n)==p);
    }
    assert(ans[0]<C && C<=ans[1]);
    for(int side=0;side<2;side++) {
        U L=side?C:ans[0]+1, R=side?ans[1]:C;
        while(L<R) {
            int h=std::min(__builtin_ctzll(L),63-__builtin_clzll(R-L));
            cert[used++]=exclusion(n,n-h,L>>h);
            L+=U(1)<<h;
        }
    }
    return used;
}
''')
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert compiler, "no native compiler"
subprocess.run([compiler,"-std=c++17","-O3","-shared","-fPIC",str(cpp),
                "-o",str(work/"extrema.so")], check=True)

(work/"driver.py").write_text(r'''
from pathlib import Path
from collections import Counter
import ctypes as ct, gzip, hashlib, time
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/"extrema.so"))
U=ct.c_uint64
lib.minimum.argtypes=[U,ct.c_int]
lib.minimum.restype=U
minimum=lib.minimum
lib.query.argtypes=[ct.c_int,U,ct.POINTER(U),ct.POINTER(ct.c_ubyte)]
lib.query.restype=ct.c_int
out=(U*2)()
proof=(ct.c_ubyte*128)()
def query(n,C):
    size=lib.query(n,C,out,proof)
    return out[0],out[1],bytes(proof[:size])
def gray(r):
    return r^(r>>1)
def source(k):
    # First occurrence by a scan of all Gray ranks, including the constants.
    seen=bytearray(1<<k); m=(1<<k)-1; prev=None; count=0; result=[]
    for r in range(1<<k):
        x=gray(r)
        if seen[x]: continue
        t=x
        while not seen[t]:
            seen[t]=1; t=((t<<1)&m)|(t>>(k-1))
        if prev is not None:
            assert (gray(prev)^x).bit_count()==1
            if r>prev+1: result.append((gray(prev),x))
        prev=r; count+=1
    assert count==2+((1<<k)-2)//k
    return result
def split(u,v):
    assert u!=v
    h=(u^v).bit_length()
    return ((u>>h)<<h)+(1<<(h-1))
def planted(k):
    n=3*k+2; seeds=source(k); cuts={}; hits=Counter()
    for x,y in seeds:
        for s in (1,2):
            u=minimum(((((x<<k)|x)<<k|x)<<2)|s,n)
            v=minimum(((((x<<k)|y)<<k|x)<<2)|s,n)
            C=split(u,v)
            cuts.setdefault(C,(x,y,s,min(u,v),max(u,v)))
            hits[C]+=1
    print("base",k,"nonunit source pairs",len(seeds),"plantings",sum(hits.values()),
          "distinct splits",len(cuts),"max multiplicity",max(hits.values()),flush=True)
    return cuts
def check(n,cuts,label):
    hist=Counter(); failures=[]; widest=None; both=neither=blocks=auto=0
    start=time.monotonic(); digest=hashlib.sha256()
    file=here/(label+".tsv.gz")
    with gzip.open(file,"wb",compresslevel=3) as f:
        for C,(x,y,s,u,v) in sorted(cuts.items()):
            a,b,cert=query(n,C)
            assert u<=a<C<=b<=v
            d=a^b
            assert split(a,b)==C
            e=(gray(a)^gray(b)).bit_count()
            assert (e==1)==(d&(d+1)==0)==(a+b==2*C-1)
            hist[(b>a+1,e)]+=1
            both+=int((a,b)==(u,v)); neither+=int(a!=u and b!=v)
            blocks+=len(cert); auto+=cert.count(0)
            case=(b-a,C,a,b,x,y,s)
            if widest is None or case>widest: widest=case
            if e!=1:
                A,B=gray(a),gray(b); t=B; ds=[]
                for _ in range(n):
                    ds.append((A^t).bit_count())
                    t=((t<<1)&((1<<n)-1))|(t>>(n-1))
                assert min(ds)>0
                failures.append((C,a,b,e,min(ds),x,y,s))
            line=f"{C}\t{a}\t{b}\t{x}\t{y}\t{s}\t{u}\t{v}\t{cert.hex()}\n".encode()
            f.write(line); digest.update(line)
    print(label,"histogram (gap>1,display distance)",dict(hist),
          "both/neither planted endpoints recovered (first seed per cut)",both,neither,
          "checked cells/automaton",blocks,auto,"widest (gap,C,a,b,X,Y,s)",widest,
          "failures",len(failures),failures[:10],"SHA256",digest.hexdigest(),
          "elapsed",round(time.monotonic()-start,2),flush=True)
    return failures
''')
sys.path.insert(0,str(work))
from driver import planted,check,query,minimum,gray,split
print("retained native checker, driver and certificates:",work,flush=True)
for n in range(3,10):
    M=sorted({minimum(x,n) for x in range(1,(1<<n)-1)})
    for a,b in zip(M,M[1:]):
        assert query(n,split(a,b))[:2]==(a,b)
print("checked every nonconstant neighboring pair at n=3..9",flush=True)
for k in (17,19):
    check(3*k+2,planted(k),f"planted-{3*k+2}")
```
