```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import gcd, isqrt, prod
from tempfile import TemporaryDirectory
from pathlib import Path
from shutil import which
from time import monotonic
import base64, hashlib, random, struct, subprocess, zlib
import numpy as np

start=monotonic()
def bm(v): return sum(1<<i for i in v)
def inds(m): return tuple(i for i in range(57) if m>>i&1)
@lru_cache(maxsize=180000)
def norm(w):
    g=gcd(*w)
    w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in w[::-1]))
def shape(t): return norm(tuple(x-t[0] for x in t))
def places(s):
    for w in sorted({s,tuple(s[-1]-x for x in s[::-1])}):
        for h in range(1,56//s[-1]+1):
            for j in range(57-h*s[-1]):
                yield tuple(j+h*x for x in w)

raw=zlib.decompress(base64.b85decode("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G"))
quart={bm(t) for i in range(0,len(raw),3) for t in places((0,*raw[i:i+3]))}
older=[(0,3,4,10,13),(0,1,3,8,46,51,53,54),(0,1,4,5,6,14),
       (0,6,13,15,16,18),(0,1,12,22,51,53),(0,13,15,18,31,51),
       (0,1,5,7,8,19),(0,9,12,13,22,38),(0,5,21,30,34,41),
       (0,7,11,20,25,41),(0,5,13,20,33,54),(0,5,24,33,38,54),
       (0,2,26,33,35,51),(0,4,14,34,39,52),(0,13,27,31,38,53),
       (0,2,9,19,23,26),(0,7,21,34,41,51),(0,1,12,13,22,40)]
other={bm(t) for s in older for t in places(shape(s))}
bench=[sum(isqrt(1+24*i)**2==1+24*i for i in range(n)) for n in range(58)]
span=[0]+[max([k-1]+[n for n in range(6,53) if bench[n]<k]) for k in range(1,14)]
bounds={}
for h in range(2,12):
    for r in range(h):
        line=tuple(range(r,57,h))
        for cap in sorted(set(bench[6:53])):
            n=min(len(line),max(i for i in range(6,53) if bench[i]==cap))
            if n>cap:
                for j in range(len(line)-n+1):
                    m=bm(line[j:j+n]);bounds[m]=min(bounds.get(m,57),cap)

cpp=r"""
#include <bits/stdc++.h>
using namespace std; using U=uint64_t;
U tri[57][57][57]; int spanmin[14],sel[14],D; vector<U> extra,ending[57];
vector<pair<U,int>> caps; FILE *out;
void go(int k,U mask,U avail){
    int need=12-k,lo=sel[k]+1,hi=D-spanmin[13-k];
    for(int i=0;i<k;i++)lo=max(lo,sel[1+i]+spanmin[k-i+1]);
    if(lo>hi)return;
    avail&=(~U(0)<<lo);U opts=avail&((U(1)<<(hi+1))-1);
    while(opts){
        if(__builtin_popcountll(avail)<need)return;
        U b=opts&-opts;opts^=b;avail^=b;
        int x=__builtin_ctzll(b);U next=mask|b;bool ok=true;
        for(U w:ending[x])if((next&w)==w){ok=false;break;}
        if(!ok)continue;
        if(need==1){
            for(auto c:caps)if(__builtin_popcountll(next&c.first)>c.second){ok=false;break;}
            if(ok&&fwrite(&next,8,1,out)!=1)abort();
        }else{
            U ban=0;
            for(int i=0;i<=k;i++)for(int j=0;j<i;j++)ban|=tri[x][sel[i]][sel[j]];
            if(__builtin_popcountll(avail&~ban)<need-1)continue;
            sel[k+1]=x;go(k+1,next,avail&~ban);
        }
    }
}
int main(int argc,char **argv){
    out=fopen(argv[1],"wb");if(!out)return 1;
    int a,b,c;cin>>a>>b>>c;for(int &x:spanmin)cin>>x;
    while(a--){U w;cin>>w;array<int,4> t;
        for(int &x:t){x=__builtin_ctzll(w);w&=w-1;}
        do{tri[t[0]][t[1]][t[2]]|=U(1)<<t[3];}while(next_permutation(t.begin(),t.end()));}
    while(b--){U w;cin>>w;extra.push_back(w);}
    while(c--){U w;int k;cin>>w>>k;caps.emplace_back(w,k);}
    for(D=spanmin[13];D<=56;D++){
        for(auto &v:ending)v.clear();
        U ends=(U(1)<<D)|1,inside=(U(1)<<(D+1))-1;
        for(U w:extra)if((w&inside)==w){U v=w&~ends;ending[63-__builtin_clzll(v)].push_back(v);}
        sel[0]=D;sel[1]=0;go(1,ends,inside&~ends);
    }
    return fclose(out)!=0;
}
"""
with TemporaryDirectory() as d:
    p=Path(d); (p/"e.cpp").write_text(cpp)
    subprocess.run([which("g++"),"-O3","-std=c++17",str(p/"e.cpp"),"-o",str(p/"e")],check=True)
    data="\n".join([f"{len(quart)} {len(other)} {len(bounds)}"," ".join(map(str,span)),
                    *map(str,sorted(quart)),*map(str,sorted(other)),
                    *(f"{m} {c}" for m,c in bounds.items())])
    subprocess.run([str(p/"e"),str(p/"p")],input=data,text=True,check=True)
    pool=np.sort(np.fromfile(p/"p",dtype=np.uint64))
def digest(b):return hashlib.sha256(b).hexdigest()
assert digest(pool.astype("<u8").tobytes())=="7e3b6e55627defa43f96d3931fb982df6baab562d6d03f61b1087e811498baab"
N=len(pool); masks=list(map(int,pool))
col=[int.from_bytes(np.packbits(((pool>>i)&1).astype('u1'),bitorder="little").tobytes(),"little")
     for i in range(57)]
def coverage(s,alive):
    out=0
    for a,b,c,d,e,f in places(s):
        out |= alive&col[a]&col[b]&col[c]&col[d]&col[e]&col[f]
    return out

@lru_cache(maxsize=50000)
def factors(n):
    ans=[];d=2
    while d*d<=n:
        if n%d==0:
            ans.append(d)
            while n%d==0:n//=d
        d+=1 if d==2 else 2
    if n>1:ans.append(n)
    return tuple(ans)
def insert(B,w):
    while w:
        j=w.bit_length()-1
        if j not in B:B[j]=w;return
        w^=B[j]
@lru_cache(maxsize=250000)
def loc(p,x):
    assert x
    v=0
    while x%p==0:x//=p;v^=1
    return v+2*((x%8)//2 if p==2 else int(pow(x%p,(p-1)//2,p)!=1))
@lru_cache(None)
def hil(p,a,b):
    if p==2:return (((a>>1)&(b>>1))^(a&(b>>1))^(a&(b>>2))^
                     (b&(a>>1))^(b&(a>>2)))&1
    return ((a&b&((p-1)//2))^(a&(b>>1))^(b&(a>>1)))&1

def rankbound(s):
    choices=[]
    for a in s:
        v=[a-j for j in s if j!=a];L=prod(v)
        roots=sorted(-L//x for x in v)
        g=gcd(*(x-roots[0] for x in roots));h=1
        for p in factors(g):
            while g%(p*p)==0:g//=p*p;h*=p
        e=tuple((x-roots[0])//(h*h) for x in roots)
        choices.append((e[-1],e))
    _,e=min(choices)
    primes=sorted({2}.union(*(factors(y-x) for x,y in combinations(e,2))))
    gens=(-1,*primes);n=len(gens);rows={}
    for j in range(n):insert(rows,sum(1<<(j+i*n) for i in range(5)))
    for w in range(1,32):
        if not ((w&30).bit_count()%2 or (w&24).bit_count()%2):
            insert(rows,sum(1<<(i*n) for i in range(5) if w>>i&1))
    for j,p in enumerate(primes,1):
        k=3 if p==2 else 2;want=6 if p==2 else 4;B={}
        def sample(h,den=1):
            t=[h-den*r for r in e]
            if 0 in t:
                z=t.index(0);t[z]=prod(t[:z]+t[z+1:])
            a,b,c,d,f=(loc(p,y) for y in t)
            if not (a^b^c^d^f):insert(B,a|(b<<k)|(c<<(2*k))|(d<<(3*k))|(f<<(4*k)))
        for r in e:sample(r)
        if p==2:
            for u in range(1,16,2):sample(u,4)
        scale=1
        while len(B)<want and scale<=8*p*p*e[-1]:
            for r in e:
                for u in (range(1,8,2) if p==2 else range(1,p)):sample(r+scale*u)
                if len(B)==want:break
            scale*=p
        assert len(B)<=want
        v=[loc(p,g) for g in gens]
        R=[sum(hil(p,u,z)<<j for j,z in enumerate(v)) for u in range(1<<k)]
        for w in B.values():
            insert(rows,sum(R[(w>>(k*i))% (1<<k)]<<(n*i) for i in range(5)))
        for i in range(5):
            if all((e[i]-e[h])%p for h in range(5) if h!=i):
                insert(rows,1<<(n*i+j))
    r=5*n-len(rows)-4
    assert r>=0
    return r

P=(7,11,13,17,19,23,29,31,37,41,43)
local={}
for p in P:
    qr={i*i%p for i in range(1,p)}
    local[p]=[bm(z+sign*p for z in range(p) for sign in range(2)
                 if (z-i)%p==0 or int((z-i)%p in qr)==sign) for i in range(57)]
def good(s,p):
    a,b,c,d,e,f=s;v=local[p]
    return not (v[a]&v[b]&v[c]&v[d]&v[e]&v[f]) and len({i%p for i in s})==6

class BadChart(Exception):pass
def direction(s,p,limit=110):
    M=p*p
    def trim(v):
        v=[x%M for x in v]
        while v and not v[-1]:v.pop()
        return tuple(v)
    def sub(v,w):
        return trim((v[i] if i<len(v) else 0)-(w[i] if i<len(w) else 0)
                    for i in range(max(len(v),len(w))))
    def mul(a,b):
        if not a or not b:return ()
        t=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):t[i+j]+=x*y
        return trim(t)
    def scale(a,c):return trim(c*x for x in a)
    def div(a,b):
        if not b or b[-1]%p==0:raise BadChart
        iv=pow(b[-1],-1,M); q=[0]*max(0,len(a)-len(b)+1);a=list(a)
        while len(a)>=len(b):
            d=len(a)-len(b);z=a[-1]*iv%M;q[d]=z
            for j,v in enumerate(b):a[d+j]=(a[d+j]-z*v)%M
            while a and not a[-1]:a.pop()
        return trim(q),tuple(a)
    def rem(a,b):return div(a,b)[1]
    def inverse(a,u):
        a=rem(a,u);a0=a[0] if a else 0
        if len(u)==2:
            if a0%p==0:raise BadChart
            return (pow(a0,-1,M),)
        if len(u)!=3:raise BadChart
        a1=a[1] if len(a)>1 else 0
        v0=a0-a1*u[1];det=a0*v0+a1*a1*u[0]
        if det%p==0:raise BadChart
        return scale((v0,-a1),pow(det,-1,M))
    def reduce(u,v):
        v=rem(v,u)
        while len(u)>3:
            h,r=div(sub(f,mul(v,v)),u)
            assert not r
            if not h or h[-1]%p==0:raise BadChart
            u=scale(h,pow(h[-1],-1,M));v=rem(scale(v,-1),u)
        assert not rem(sub(f,mul(v,v)),u)
        return u,v
    def add(A,B,dbl):
        u,v=A;w,z=B
        if len(u)<2 or len(w)<2:raise BadChart
        if dbl:
            h,r=div(sub(f,mul(v,v)),u);assert not r
            k=rem(mul(h,inverse(scale(v,2),u)),u)
        else:k=rem(mul(sub(z,v),inverse(u,w)),w)
        return reduce(mul(u,w),sub(v,scale(mul(k,u),-1)))
    L=prod(-x for x in s[1:]);f=(1,)
    for i in s[1:]:f=mul(f,(-L//i,1))
    y=L**2%M;pts={1:((0,1),(y,))};seen={}
    def inspect(i,V):
        u,v=V
        if len(u)!=3 or (u[1]**2-4*u[0])%p==0:return
        try:iv=inverse(scale(v,2),u)
        except BadChart:return
        for n,b,inv in ((i,v,iv),(-i,scale(v,-1),scale(iv,-1))):
            key=tuple(x%p for x in (*u[:2],*(b+(0,)*(2-len(b)))))
            if key not in seen:
                seen[key]=(n,u);continue
            j,w=seen[key]
            du=tuple((u[t]-w[t])//p for t in range(2))
            t=rem(mul((0,1),mul(du,inv)),u)
            J=-(t[1] if len(t)>1 else 0)%p
            if J:return j,n,J
    v=[y]
    for n in range(2,9):
        j=n-1
        a=(f[j] if j<len(f) else 0)-sum(v[i]*v[j-i] for i in range(1,j))
        v.append(a*pow(2*y,-1,M)%M)
        try:pts[n]=reduce((0,)*n+(1,),tuple(v))
        except BadChart:continue
        cert=inspect(n,pts[n])
        if cert:return cert
    for n in range(9,limit+1):
        for i in range(n//2,0,-1):
            if i not in pts or n-i not in pts:continue
            try:D=add(pts[i],pts[n-i],i==n-i)
            except BadChart:continue
            pts[n]=D;break
        else:continue
        cert=inspect(n,D)
        if cert:return cert

assert good((0,5,21,30,34,41),19)
assert rankbound((0,5,21,30,34,41))==1
assert direction((0,5,21,30,34,41),19)==(-33,37,10)
def ids(x):
    while x:
        b=x&-x;x^=b;yield b.bit_length()-1

# Only exact certificates remove bits. Sampling affects the order in which
# sextuples are tried, never membership of a mask in the remainder.
alive=(1<<N)-1
tried=set();certs=[];hist=Counter()
records=bytearray()
epoch=0
while alive and monotonic()-start<246:
    epoch+=1
    ids0=list(ids(alive));n0=len(ids0)
    rng=random.Random(571400+epoch)
    ss=rng.sample(ids0,min(192,n0))
    freq=Counter()
    for i in ss:freq.update({shape(t) for t in combinations(inds(masks[i]),6)})
    ordered=sorted(freq,key=lambda s:(-freq[s],s[-1],s))
    before=len(certs)
    for s in ordered:
        if monotonic()-start>=246 or alive.bit_count()*2<=n0:break
        if s in tried:continue
        tried.add(s)
        ps=[p for p in P if good(s,p)]
        if not ps:continue
        killed=coverage(s,alive)
        if not killed:continue
        r=rankbound(s);hist[r]+=1
        if r>1:continue
        for p in ps:
            cert=direction(s,p) if r else (0,0,0)
            if cert is None:continue
            j,n,J=cert
            records.extend(struct.pack("<5BBBhhB",*s[1:],r,p,j,n,J))
            alive^=killed;certs.append((s,r,p,j,n,J))
            break
    print("Round",epoch,"live",n0,"->",alive.bit_count(),"new certificates",len(certs)-before,
          "rank tests",sum(hist.values()),"seconds",round(monotonic()-start,1),flush=True)
    if n0==alive.bit_count() and n0<=len(ss):break
    if n0==alive.bit_count() and monotonic()-start>=246:break

res=[masks[i] for i in ids(alive)]
print("Initial pool",N,"excluded",N-len(res),"surviving",len(res),
      "by span",sorted(Counter(m.bit_length()-1 for m in res).items()),
      "rank hist",sorted(hist.items()),"certificates",len(certs),
      "certificate SHA256",digest(records),
      "residual SHA256",digest(b"".join(m.to_bytes(8,"little") for m in res)),flush=True)
print("First certificates (shape,rank bound,p,m,n,J/p)",certs[:5],
      "explicit residual masks",[inds(m) for m in res[:3]],flush=True)
# A compact replay list needs only six bytes per proof: five positive
# offsets and p. The rank bound and signed log witness regenerate exactly.
manifest=bytes(x for s,r,p,j,n,J in certs for x in (*s[1:],p))
print("Replay manifest: six bytes per proof; SHA256",digest(manifest),
      "base85(zlib) length",len(base64.b85encode(zlib.compress(manifest,9))),flush=True)
if len(manifest)<24000:
    print(base64.b85encode(zlib.compress(manifest,9)).decode(),flush=True)
```
