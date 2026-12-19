```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod, isqrt
from collections import Counter
import base64, zlib, tempfile, pathlib, shutil, subprocess
from sympy import factorint

bitmap=int.from_bytes(zlib.decompress(base64.b85decode("""c-oay%XLH{2)%M#kR3?{WKIf52`*De(ua!_kdmW59Tk1^VLl?@<%06#U&G}?1^7l5_Xhzbg`moS5}c;(d$vLIH~STrwx?vM@`9Kl+BRu)EUwwO07!-}z5sZtdP#a<dGsay{d!Ciddh362uaDKvkty$iEKG0^#^>8fm-s%^r0F+u>P6EyyJ!qw@{FL+~p&&qpHO=MM<MfJy_nb5NoYF+GTukz#SQfFWi+L?+3a%`iC0426zkM7r=p^8x`v4&eYXoc_kT_J`kRePyiyH72(cKcF*Im$mS}uLbAQZTRe1VSxZZYRSZVG^m!O-luS=8p3KTp2cN&wz4!-;6SLj{bSEA+1G1e#UgEh}Qw;ON?_`^BUo|bGxlDXGPo%dlV+U&trO&MN52+Cs%m""")), 'little')
def rev(s):
    return tuple(s[-1]-v for v in s[::-1])
def rt(x):
    x=F(x)
    if x<0: return None
    a,b=isqrt(x.numerator),isqrt(x.denominator)
    return F(a,b) if a*a==x.numerator and b*b==x.denominator else None
def torsion(i,j,k):
    r=(-j*k,-i*k,-i*j)
    x=F((i+j+k)**2,4)+sum(r)
    A=-sum(r)
    B=sum(v*w for v,w in combinations(r,2))
    C=-prod(r)
    if x not in r:
        if 3*x**4+4*A*x**3+6*B*x*x+12*C*x+4*A*C-B*B==0:
            xs={x,*map(F,r)}
            for s in r:
                xs.add(s+prod(s-t for t in r if s!=t)/(x-s))
            return r,xs
        x4=(3*x*x+2*A*x+B)**2/(4*prod(x-s for s in r))-A-2*x
        if x4 not in r:
            return r,None
    xs=set(map(F,r))
    last=xs.copy()
    for _ in range(2):
        new=set()
        for u in last:
            a,b,c=[rt(u-s) for s in r]
            if None not in (a,b,c):
                for sb,sc in product((-1,1),repeat=2):
                    new.add(u+sb*a*b+sc*a*c+sb*sc*b*c)
        last=new-xs
        xs|=new
    return r,xs

def divisors(n):
    ds=[1]
    for p in factorint(abs(n)):
        ds += [p*s for s in ds]
    return sorted(ds)

shapes=[(0,i,j,k) for k in range(3,57) for i,j in combinations(range(1,k),2)
        if gcd(gcd(i,j),k)==1 and (0,i,j,k)<=rev((0,i,j,k))]
rows=[]
inf=0
for h,s in enumerate(shapes):
    if bitmap>>h&1: continue
    r,xs=torsion(*s[1:])
    if xs is None:
        inf+=1
        continue
    assert 0 in xs and all(rt(prod(x-t for t in r)) is not None for x in xs)
    g=prod(p**(2*(e//2)) for p,e in factorint(gcd(r[1]-r[0],r[2]-r[0])).items())
    rr=tuple((t-r[0])//g for t in r)
    xx=sorted((x-r[0])/g for x in xs)
    rows.append((s,rr,xx))
print("Known rank zero / R infinite / remaining for point search:",bitmap.bit_count(),inf,len(rows),flush=True)

# Look for provably nontorsion points on the four-index auxiliary curves.
# A negative search result will not be treated as a rank certificate.
src=r'''
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using L=long long;
using H=__int128_t;
struct Curve{array<L,3> r;vector<pair<L,L>> tors;array<vector<L>,3> ds;};
bool search(const Curve& E,int T,int V,L& n,L& den){
    static bool sq[256]={},init=false;
    if(!init){for(int i=0;i<256;i++)sq[i*i%256]=true;init=true;}
    for(int j=0;j<3;j++)for(L d:E.ds[j])for(int sign:{1,-1}){
        L s=d*sign;
        if(!j && sign<0)continue;
        for(L v=1;v<=V;v++){
            den=v*v;
            L h=(E.r[j]-E.r[(j+1)%3])*den,k=(E.r[j]-E.r[(j+2)%3])*den;
            for(L u=1;u<=T;u++){
                L l=s*u*u,m=h+l,b=k+l;
                if(!m||!b || ((s<0)^(m<0)^(b<0)))continue;
                if(!sq[(unsigned(s)*unsigned(m)*unsigned(b))&255])continue;
                H z=H(s)*m*b;
                L w=L(sqrtl((long double)z));
                while(H(w)*w>z)--w;
                while(H(w+1)*(w+1)<=z)++w;
                if(H(w)*w!=z || gcd(u,v)!=1)continue;
                n=E.r[j]*den+l;
                bool tors=false;
                for(auto [a,b]:E.tors)if(H(a)*den==H(b)*n)tors=true;
                if(!tors)return true;
            }
        }
    }
    return false;
}
int main(){
    int n;cin>>n;vector<Curve> curves(n);vector<bool> live(n,true);
    for(auto& E:curves){
        for(auto& r:E.r)cin>>r;
        int k;cin>>k;
        while(k--){L a,b;cin>>a>>b;E.tors.emplace_back(a,b);}
        for(auto& ds:E.ds){cin>>k;ds.resize(k);for(auto& x:ds)cin>>x;}
    }
    for(auto [T,V]:vector<pair<int,int>>{{24,3},{80,6},{256,12},{1024,32},{4096,64}}){
        int left=0;
        for(int i=0;i<n;i++)if(live[i]){
            L a,b;
            if(search(curves[i],T,V,a,b)){cout<<i<<" "<<a<<" "<<b<<"\n";live[i]=false;}
            else ++left;
        }
        if(left<=6)break;
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    path=pathlib.Path(tmp)
    (path/'p.cpp').write_text(src)
    subprocess.run([shutil.which('c++'),'-O3','-std=c++17',str(path/'p.cpp'),'-o',str(path/'p')],check=True)
    data=[len(rows)]
    for s,r,xs in rows:
        data.extend((*r,len(xs)))
        for x in xs: data.extend(x.as_integer_ratio())
        for j in range(3):
            ds=divisors(prod(r[j]-t for t in r if t!=r[j]))
            data.extend((len(ds),*ds))
    lines=subprocess.check_output([str(path/'p')],input=' '.join(map(str,data)),text=True).splitlines()
seen=set()
for line in lines:
    j,a,b=map(int,line.split())
    s,r,xs=rows[j]
    x=F(a,b)
    assert x not in xs and rt(prod(x-v for v in r)) is not None
    seen.add(j)
rem=[s for j,(s,r,xs) in enumerate(rows) if j not in seen]
def weight(s):
    return (1+(s!=rev(s)))*sum(57-d*s[-1] for d in range(1,56//s[-1]+1))
print("Additional positive ranks with individually checked rational witnesses:",len(seen))
print("Unresolved four-shapes and placement weights:",[(s,weight(s)) for s in rem])
print("If the supplied 232-shape and 9119-placement totals are exact, exactly 6 missing shapes have weight 71.")
# If those aggregate counts uniquely reconstruct the placement list, say so;
# if not, separate necessary from merely possible members.
def ways(items):
    dp=Counter({(0,0):1})
    for s in items:
        w=weight(s)
        dp.update({(n+1,v+w):cnt for (n,v),cnt in dp.items() if n<6 and v+w<=71})
    return dp
nw=ways(rem)[6,71]
print("Compatible choices:",nw)
if nw:
    use={s:ways([t for t in rem if t!=s])[5,71-weight(s)] for s in rem}
    print("Necessary:",[s for s in rem if use[s]==nw])
    print("Optional:",[s for s in rem if 0<use[s]<nw])
```

