```python
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import cache
from itertools import product
from collections import Counter, defaultdict
from math import prod
from subprocess import run
from time import monotonic
from sympy import Poly, cyclotomic_poly, symbols

cpp = r'''
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Z=mpz_class;
int main(){
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int N,F,M,L; cin>>N>>F>>M>>L;
    constexpr int limbs=5, bits=64*limbs;
    Z B=Z(1)<<bits;
    vector<Z> phi(M+1), w(F), v(N);
    for(int j=1;j<=M;j++){
        Z u=(Z(1)<<(bits*j))-1;
        for(int i=1;i<j;i++) if(j%i==0) mpz_divexact(u.get_mpz_t(),u.get_mpz_t(),phi[i].get_mpz_t());
        phi[j]=u;
    }
    for(Z& u:w){
        int l;cin>>l;u=1;
        while(l--){int j,e;cin>>j>>e;Z z;mpz_pow_ui(z.get_mpz_t(),phi[j].get_mpz_t(),e);u*=z;}
    }
    long long positives=0,gaps=0,negatives=0;
    int wanted=0,degbad=0,leadbad=0,lowmulti=0,maxbits=0;
    vector<uint64_t> buf;
    Z tmp,num,rem,dig,peak=0;
    for(int i=0;i<N;i++){
        int flag,D,den,g;cin>>flag>>D>>den>>g;
        if(g==-1) v[i]=w[den];
        else{
            int np,nn;cin>>np>>nn;num=0;
            while(np--){int s,h;cin>>s>>h;
                if(!h)num+=v[s];else mpz_addmul(num.get_mpz_t(),v[s].get_mpz_t(),w[h].get_mpz_t());}
            if(g) num*=w[g];
            while(nn--){int s,h;cin>>s>>h;
                if(!h)num-=v[s];else mpz_submul(num.get_mpz_t(),v[s].get_mpz_t(),w[h].get_mpz_t());}
            if(!den) v[i]=num;
            else{
                mpz_tdiv_qr(v[i].get_mpz_t(),rem.get_mpz_t(),num.get_mpz_t(),w[den].get_mpz_t());
                if(rem!=0){cerr<<"nonexact evaluation at node "<<i<<"\n";return 2;}
            }
        }
        size_t nd=(mpz_sizeinbase(v[i].get_mpz_t(),2)+bits-1)/bits;
        buf.assign(limbs*(nd+1),0);
        size_t used=0;mpz_export(buf.data(),&used,-1,8,0,0,v[i].get_mpz_t());
        int sgn=mpz_sgn(v[i].get_mpz_t()),carry=0,lo=-1,hi=-1,nz=0;
        Z first,last;
        for(size_t d=0;d<nd || carry;d++){
            mpz_import(dig.get_mpz_t(),limbs,-1,8,0,0,buf.data()+limbs*d);
            if(carry)dig+=1;
            carry=mpz_tstbit(dig.get_mpz_t(),bits) || mpz_tstbit(dig.get_mpz_t(),bits-1);
            if(carry)dig-=B;
            if(sgn<0)dig=-dig;
            maxbits=max(maxbits,(int)mpz_sizeinbase(dig.get_mpz_t(),2));
            if(!flag || dig==0)continue;
            if(lo<0){lo=d;first=dig;} hi=d;last=dig;nz++;
            if(dig<0){
                if(negatives<4)cout<<"NEG node "<<i<<" degree "<<d<<" coefficient "<<dig<<endl;
                negatives++;
            }else{positives++;if(dig>peak)peak=dig;}
        }
        if(flag){
            wanted++;degbad+=(hi!=D);leadbad+=(last!=1);lowmulti+=(first>1);
            if(lo>=0)gaps+=hi-lo+1-nz;
            if(flag==2 && lo>=0){
                int d=(lo+hi)/2;
                // Extract the centered digit by rounding away the lower positions.
                tmp=v[i]; if(d)tmp+=Z(1)<<(bits*d-1);
                tmp>>=bits*d;mpz_fdiv_r_2exp(tmp.get_mpz_t(),tmp.get_mpz_t(),bits);
                if(mpz_tstbit(tmp.get_mpz_t(),bits-1))tmp-=B;
                cout<<"sample support "<<lo<<" "<<hi<<" endpoints "<<first<<" "<<last
                    <<" degree "<<d<<" coefficient "<<tmp<<endl;
            }
        }
    }
    cout<<"polys "<<wanted<<" positives "<<positives<<" negatives "<<negatives<<" gaps "<<gaps
        <<" bad_degrees "<<degbad<<" nonmonic "<<leadbad<<" lowest_gt_1 "<<lowmulti
        <<" peak "<<peak<<" residual_bound_bits_at_most "<<L+maxbits<<" radix_bits "<<bits<<endl;
    if(L+maxbits>bits){cerr<<"insufficient radix for residual certificate\n";return 3;}
}
'''

@cache
def cols(n,w,cap=40):
    if not w: return ((),) if not n else ()
    return tuple((v,)+z for v in range(min(n,cap),-1,-1) for z in cols(n-v,w-1,v))
def above(b,a):
    return b[0]>=a[0] and b[0]+b[1]>=a[0]+a[1] and b[3]<=a[3]
@cache
def rows(a): return tuple(sum(h>i for h in a) for i in range(a[0]))
@cache
def out(a):
    j=max(i for i,v in enumerate(a) if v)
    r=a[j]; x=a[:j]+(0,)*(4-j)
    ys=[]
    for ds in product(*(range(v-u+1) for v,u in zip(x,x[1:]))):
        d=r-sum(ds)
        if d>=0:
            y=tuple(v+h for v,h in zip(x,(d,)+ds))
            if y!=a: ys.append(y)
    return x,r,tuple(ys)
@cache
def down(b,r):
    m=tuple(v-u for v,u in zip(b,b[1:]+(0,)))
    return tuple(tuple(v-h for v,h in zip(b,(r-sum(t),)+t))
                 for t in product(*(range(min(h,r)+1) for h in m[1:]))
                 if 0<=r-sum(t)<=m[0])
def grid(n):
    A=cols(n,4)
    S=[a for a in A if a[0]>a[1]>a[2]>a[3]>0]
    T=[b for b in A if b[3]==0 and b[2]>=2 and b[1]-b[2]>=2 and b[0]-b[1]>=6]
    return {(a,b) for a in S for b in T if above(b,a)}
def nodes_for(pairs):
    todo=list(pairs); needed=defaultdict(set)
    while todo:
        a,b=todo.pop()
        if b in needed[a]:continue
        needed[a].add(b)
        if a==b:continue
        x,r,ys=out(a)
        todo.extend((y,b) for y in ys if above(b,y))
        todo.extend((x,z) for z in down(b,r) if above(z,x))
    return [(a,b) for a in sorted(needed,key=lambda a:(sum(a),tuple(-h for h in a)))
            for b in sorted(needed[a])]
def cy(raw):
    c=Counter()
    for m,e in raw.items():
        assert m>0
        if e:
            for j in range(2,m+1):
                if not m%j:c[j]+=e
    return Counter({j:v for j,v in c.items() if v})
@cache
def hook(a,k):
    return cy(Counter(k*(s-1-j)+a[j]-i for i,s in enumerate(rows(a)) for j in range(s)))
@cache
def psi(x,y,k):
    raw=Counter();yr=rows(y)
    for i,s in enumerate(rows(x)):
        if yr[i]!=s:continue
        for j in range(s):
            if x[j]==y[j]:continue
            arm=s-1-j; ly=y[j]-1-i; lx=x[j]-1-i
            raw[k*arm+ly+1]+=1;raw[k*(arm+1)+lx]+=1
            raw[k*(arm+1)+ly]-=1;raw[k*arm+lx+1]-=1
    return cy(raw)
@cache
def weights(a,k):
    x,r,ys=out(a); h=hook(a,k)
    def ratio(g,p):
        v=h.copy();v.subtract(g);v.update(p);return v
    rr=[ratio(hook(x,k),{})]+[ratio(hook(y,k),psi(x,y,k)) for y in ys]
    den=Counter()
    for v in rr:den |= -v
    return den,tuple(v+den for v in rr)
@cache
def gauss(n,r):
    return Counter({j:1 for j in range(2,n+1) if n//j-r//j-(n-r)//j})
@cache
def hl(b,z):
    c=Counter()
    for h,h1,g in zip(b,b[1:]+(0,),z):c.update(gauss(h-h1,h-g))
    return c
@cache
def phinorm(j):
    u=symbols('u')
    return sum(abs(int(v)) for v in Poly(cyclotomic_poly(j,u),u).all_coeffs())
def D(a,b,k):
    return k*sum(i*v for i,v in enumerate(a))+sum(v*(v-1)//2 for v in b)

def test(n,k,wd):
    start=monotonic()
    wanted=grid(n); sample=max(sorted(wanted),key=lambda ab:D(*ab,k))
    nodes=nodes_for(wanted); ix={ab:i for i,ab in enumerate(nodes)}
    factors=[]; ids={}; norms=[]
    def weight(c):
        f=tuple(sorted((j,e) for j,e in c.items() if e))
        if f not in ids:
            assert all(e>0 for j,e in f)
            ids[f]=len(factors);factors.append(f);norms.append(prod(phinorm(j)**e for j,e in f))
        return ids[f]
    assert weight({})==0
    data=[]; bound=1; cached={}
    for i,(a,b) in enumerate(nodes):
        flag=int((a,b) in wanted)+int((a,b)==sample); d=D(a,b,k)
        if a==b:
            h=weight(hook(a,k));data.append((flag,d,h,-1));bound=max(bound,1+norms[h]);continue
        x,r,ys=out(a)
        if a not in cached:
            den,ws=weights(a,k);cached[a]=(weight(den),tuple(map(weight,ws)))
        den,ws=cached[a]
        pos=[(ix[x,z],weight(hl(b,z))) for z in down(b,r) if above(z,x)]
        neg=[(ix[y,b],v) for y,v in zip(ys,ws[1:]) if above(b,y)]
        assert all(j<i for j,h in pos+neg)
        bound=max(bound,norms[den]+norms[ws[0]]*sum(norms[h] for j,h in pos)+sum(norms[h] for j,h in neg))
        data.append((flag,d,den,ws[0],len(pos),len(neg),*(v for e in pos+neg for v in e)))
    path=wd/'data'
    with path.open('w') as f:
        print(len(nodes),len(factors),max(j for v in factors for j,e in v),bound.bit_length(),file=f)
        for v in factors:print(len(v),*(t for p in v for t in p),file=f)
        for row in data:print(*row,file=f)
    print("n,k",n,k,"nodes",len(nodes),"sample columns",sample,"plan sec",round(monotonic()-start,1),flush=True)
    with path.open() as f:
        ans=run([str(wd/'check')],stdin=f,capture_output=True,text=True)
    print(ans.stdout,ans.stderr,"elapsed",round(monotonic()-start,1),flush=True)
    for ln in ans.stdout.splitlines():
        if ln.startswith('NEG'):print('candidate columns',nodes[int(ln.split()[2])],flush=True)
    ans.check_returncode()

with TemporaryDirectory(prefix="mixed4_",dir=".") as name:
    wd=Path(name).resolve()
    (wd/'check.cpp').write_text(cpp)
    run(['g++','-O2','-std=c++17',str(wd/'check.cpp'),'-lgmpxx','-lgmp','-o',str(wd/'check')],check=True)
    for n,k in [(32,2),(32,3),(36,2),(36,3)]:
        test(n,k,wd)
```
