```python
import base64, zlib, tempfile, subprocess, time
from pathlib import Path
from math import factorial, prod
import numpy as np

# Rebuild the same symbolic branch/elimination table as in turn 3.
exec(zlib.decompress(base64.b64decode("""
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
""")))

@cache
def chi(p,r):
    if not r:
        return int(not p)
    L=len(p)
    beads=tuple(w+L-1-i for i,w in enumerate(p))
    ans=0
    for i,b in enumerate(beads):
        z=b-r[0]
        if z<0 or z in beads:
            continue
        moved=sorted(beads[:i]+beads[i+1:]+(z,),reverse=True)
        nu=tuple(w-L+1+j for j,w in enumerate(moved) if w-L+1+j)
        ans+=(-1)**sum(z<x<b for x in beads)*chi(nu,r[1:])
    return ans

asc=P[::-1]
zz=[prod(a**h*factorial(h) for a,h in Counter(r).items()) for r in asc]
X=np.array([[chi(p,r) for r in asc] for p in asc],dtype=np.int64)
assert np.array_equal(X.T@X,np.diag(zz))
primes=[8383489,8382977,8380417,8378369,8372737]
height=40367866369149686884150600192
assert prod(primes)>height+2**63

dump=r'''
FILE *out=nullptr;
void paircheck(int i,int j,int f,int m,const V &r){
    if(!out){out=fopen("REFPATH","wb");assert(out);}
    int ij[]={230-i,230-j};assert(fwrite(ij,4,2,out)==2);
    for(int k=2;k<=3;k++){
        vector<I>x((r.Q-1)*k+r.T+16-m);
        for(int a=0;a<r.Q;a++)for(int b=0;b<r.T;b++)x[a*k+b]+=r.c[a*r.T+b];
        for(int h=0;h<16-m;h++)for(int d=int(x.size())-1;d>=1;d--)x[d]-=x[d-1];
        while(!x.empty()&&!x.back())x.pop_back();
        int n=x.size();assert(n>0&&n<=1+(k==2?376:496));
        assert(fwrite(&n,4,1,out)==1&&fwrite(x.data(),8,n,out)==size_t(n));
    }
}
void endcheck(){assert(!fclose(out));}
'''

gs=r'''
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cassert>
#include <array>
#include <vector>
#include <algorithm>
#include <chrono>
#include <utility>
using namespace std;
using U=uint32_t;using D=uint64_t;using I=int64_t;
constexpr int N=231,M=512,E=22025;
using Mat=array<array<U,N>,N>;
Mat chars,hl,mq,xt;int raw[N][N],idx[N][N],bitrev[M];
vector<int> part[N];array<pair<int,int>,16> hook[N];D zz[N];
vector<vector<I>> expected[2];
int rd(){int x;assert(scanf("%d",&x)==1);return x;}
template<U p> U mul(U a,U b){return D(a)*b%p;}
template<U p> U sub(U a,U b){return a>=b?a-b:a+p-b;}
template<U p> U power(U x,U e){U z=1;for(;e;e>>=1,x=mul<p>(x,x))if(e&1)z=mul<p>(z,x);return z;}
template<U p> U dot(const U *x,const U*y,int n){
    static_assert(D(N)*p*p < (D(1)<<56));
    D s=0;for(int j=0;j<n;j++)s+=D(x[j])*y[j];return s%p;
}
template<U p> U gen(){
    vector<int> fac;int a=p-1;
    for(int i=2;i*i<=a;i++)if(a%i==0){fac.push_back(i);while(a%i==0)a/=i;}
    if(a>1)fac.push_back(a);
    for(U s=2;;s++){
        bool ok=true;for(int r:fac)if(power<p>(s,(p-1)/r)==1)ok=false;
        if(ok)return s;
    }
}
template<U p> void verify(){
    auto start=chrono::steady_clock::now();
    U s=gen<p>(),w=power<p>(s,(p-1)/M);
    assert(power<p>(w,M/2)==p-1);
    U om[M]={1},scale[M]={1};
    for(int d=1;d<M;d++){om[d]=mul<p>(om[d-1],w);scale[d]=mul<p>(scale[d-1],s);}
    vector<array<U,M>> ev[2];
    for(int h=0;h<2;h++){
        ev[h].resize(E);
        for(int e=0;e<E;e++){
            auto &v=ev[h][e];const auto &c=expected[h][e];
            for(int d=0;d<(int)c.size();d++)
                v[bitrev[d]]=mul<p>((c[d]%I(p)+p)%p,scale[d]);
            for(int l=2;l<=M;l*=2)for(int a=0;a<M;a+=l)for(int j=0;j<l/2;j++){
                U x=v[a+j],y=mul<p>(v[a+j+l/2],om[j*M/l]);
                v[a+j]=x+y>=p?x+y-p:x+y;v[a+j+l/2]=sub<p>(x,y);
            }
        }
    }
    U iz[N];
    for(int i=0;i<N;i++){
        iz[i]=power<p>(zz[i]%p,p-2);
        for(int j=0;j<N;j++)chars[i][j]=(raw[i][j]%int(p)+int(p))%int(p);
    }
    for(int u=0;u<M;u++){
        U t=mul<p>(s,om[u]),powt[81]={1},one[81],inv[17];
        for(int j=1;j<=80;j++){powt[j]=mul<p>(powt[j-1],t);one[j]=sub<p>(1,powt[j]);assert(one[j]);}
        for(int h=1;h<=16;h++)inv[h]=power<p>(one[h],p-2);
        for(int k:{0,2,3}){
            Mat &L=k?mq:hl;U norm_inv[N],weight[N],c[N],cp[N],f[17];
            for(int h=1;h<=16;h++)f[h]=mul<p>(inv[h],k?one[k*h]:1);
            for(int i=0;i<N;i++){
                weight[i]=iz[i];
                for(int h:part[i])weight[i]=mul<p>(weight[i],f[h]);
                c[i]=cp[i]=1;
                for(auto [a,b]:hook[i]){
                    if(k||!a)c[i]=mul<p>(c[i],one[k*a+b]);
                    if(k)cp[i]=mul<p>(cp[i],one[k*(a+1)+b-1]);
                }
            }
            // In increasing dominance-compatible order, S=L P. LDL^T is
            // Gram-Schmidt on the Schurs; G_ij=sum_r chi_i(r)chi_j(r)weight_r.
            for(int i=0;i<N;i++){
                U v[N],inner[N];
                for(int h=0;h<N;h++)v[h]=mul<p>(weight[h],chars[i][h]);
                for(int j=0;j<=i;j++){
                    U g=dot<p>(v,chars[j].data(),N);
                    inner[j]=sub<p>(g,dot<p>(inner,L[j].data(),j));
                    if(j<i)L[i][j]=mul<p>(inner[j],norm_inv[j]);
                    else{
                        assert(inner[j]&&mul<p>(inner[j],c[j])==cp[j]);
                        norm_inv[j]=power<p>(inner[j],p-2);L[i][j]=1;
                    }
                }
            }
            if(!k)continue;
            for(int i=0;i<N;i++)for(int j=0;j<=i;j++){
                U x=xt[j][i]=sub<p>(hl[i][j],dot<p>(&mq[i][j],&xt[j][j],i-j));
                U got=mul<p>(x,c[i]);int e=idx[i][j];
                U ref=e<0?0:ev[k-2][e][u];
                if(got!=ref){
                    printf("mismatch p=%u node=%d k=%d ascending i=%d j=%d GS=%u ref=%u\n",p,u,k,i,j,got,ref);
                    fflush(stdout);abort();
                }
            }
        }
    }
    printf("GS p=%u: all 512 nodes, both k, all entries and pivots agree; %.2fs\n",p,
        chrono::duration<double>(chrono::steady_clock::now()-start).count());fflush(stdout);
}
int main(int argc,char**argv){
    for(int i=0;i<N;i++){
        int l=rd();while(l--)part[i].push_back(rd());
        for(auto &ab:hook[i]){int a=rd(),b=rd();ab={a,b};}
        unsigned long long z;assert(scanf("%llu",&z)==1);zz[i]=z;
        for(int j=0;j<N;j++)raw[i][j]=rd();
        fill(idx[i],idx[i]+N,-1);
    }
    for(int d=0;d<M;d++)for(int j=0;j<9;j++)bitrev[d]|=((d>>j)&1)<<(8-j);
    FILE *f=fopen(argv[1],"rb");assert(f);
    for(int e=0;e<E;e++){
        int ij[2];assert(fread(ij,4,2,f)==2);
        assert(idx[ij[0]][ij[1]]==-1);idx[ij[0]][ij[1]]=e;
        for(int h=0;h<2;h++){
            int n;assert(fread(&n,4,1,f)==1&&n>0&&n<=M);
            expected[h].emplace_back(n);assert(fread(expected[h].back().data(),8,n,f)==size_t(n));
        }
    }
    assert(fgetc(f)==EOF);fclose(f);
    verify<8383489>();verify<8382977>();verify<8380417>();verify<8378369>();verify<8372737>();
}
'''

with tempfile.TemporaryDirectory(prefix="gs16-") as tmp:
    path=Path(tmp)
    run(dump.replace("REFPATH",str(path/"ref")))
    with (path/"data").open("w") as data:
        for i,p in enumerate(asc):
            ab=[v for ab,n in hooks(p).items() for _ in range(n) for v in ab]
            print(len(p),*p,*ab,zz[i],*X[i],file=data)
    (path/"gs.cpp").write_text(gs)
    subprocess.run(["c++","-O3","-march=native","-std=c++17",str(path/"gs.cpp"),"-o",str(path/"gs")],check=True)
    with (path/"data").open("rb") as data:
        subprocess.run([str(path/"gs"),str(path/"ref")],stdin=data,check=True)
print("Exact GS polynomial comparisons:",2*22025,"prime product:",prod(primes),
      "degree bounds: 376, 496; difference coefficient bound:",height+2**63)
```
