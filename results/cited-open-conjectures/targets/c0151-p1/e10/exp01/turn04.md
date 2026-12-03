```python
from pathlib import Path
import tempfile, subprocess, hashlib, struct, random
from collections import Counter

# Rebuild the census and run the first lift cut in the SAME process.
# IDs use bit i+j*(j-1)/2 for the edge {i,j}, i<j.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t; using I=int64_t; using Wide=__int128_t;
using R=array<int,10>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
R decode(U c,int n){
    R a{}; for(int j=1,k=0;j<n;j++)for(int i=0;i<j;i++,k++)
        if((c>>k)&1){a[i]|=1<<j;a[j]|=1<<i;}
    return a;
}
void refine(const R&a,R& p,int& k){
    for(int s=0;s<k;s++)for(int t=0;t<k;t++){
        int cell=p[t]; if(!(cell&(cell-1)))continue;
        int b[11]={},l=0;
        for(int z=cell;z;z&=z-1)b[pc(a[lo(z)]&p[s])]|=z&-z;
        for(int z:b)l+=(z!=0);
        if(l==1)continue;
        for(int j=k-1;j>t;j--)p[j+l-1]=p[j];
        int h=t;for(int z:b)if(z)p[h++]=z;
        k+=l-1;refine(a,p,k);return;
    }
}
U canon(const R&a,R p,int k,int n){
    if(k==n){
        U c=0;for(int j=1,h=0;j<n;j++)for(int i=0;i<j;i++,h++)
            if(a[lo(p[j])]&p[i])c|=U(1)<<h;
        return c;
    }
    int t=-1;
    for(int j=0;j<k;j++)if(pc(p[j])>1 && (t<0||pc(p[j])<pc(p[t])))t=j;
    U best=~U(0);int seen=0;
    for(int z=p[t];z;z&=z-1){
        int i=lo(z),bit=1<<i;bool twin=false;
        for(int v=seen;v;v&=v-1){int j=lo(v);
            if(((a[i]^a[j])&~(bit|(1<<j)))==0){twin=true;break;}}
        if(twin)continue;
        seen|=bit;R q=p;
        for(int j=k-1;j>t;j--)q[j+1]=q[j];
        q[t]=bit;q[t+1]=p[t]^bit;int h=k+1;
        refine(a,q,h);best=min(best,canon(a,q,h,n));
    }return best;
}
bool conn(const R&a,int n,bool comp){
    int seen=1,todo=1;
    while(todo){int i=lo(todo);todo&=todo-1;
        int fresh=(comp?~a[i]:a[i])&((1<<n)-1)&~seen;
        todo|=fresh;seen|=fresh;}
    return seen==(1<<n)-1;
}
bool color(const R&a,int left,int x,int y,int z){
    if(!left)return true;
    int i=-1,best=-1;
    for(int t=left;t;t&=t-1){int j=lo(t),b=a[j];
        int s=16*((bool)(b&x)+(bool)(b&y)+(bool)(b&z))+pc(b&left);
        if(s>best){i=j;best=s;}}
    int b=a[i],bit=1<<i,L=left^bit;
    return (!(b&x)&&color(a,L,x|bit,y,z))||
           (x&&!(b&y)&&color(a,L,x,y|bit,z))||
           (y&&!(b&z)&&color(a,L,x,y,z|bit));
}
bool saturated(const R&a,int n){
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(!(a[i]&(1<<j))){
        int c=a[i]&a[j];bool blocked=false;
        for(int z=c;z;z&=z-1)if(a[lo(z)]&c){blocked=true;break;}
        if(!blocked)return false;
    }return true;
}
bool twins(const R&a,int n){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]==a[j])return true;
    return false;
}
// For an interior stationary crossing, H_ii >= p/rho >= 3p/2,
// H=S_+ normalized on both sides by W^(-1/2). On row i, the
// weighted square norm is p and the weighted sum on N(i) is p.
// Thus p >= p^2/d_i + w_i*(3p/2)^2, implying 9d_i > 4(1+w_i).
// M=9A-4I+5J. A nonzero nonnegative integer z with Mz <= 9 sum(z)
// contradicts 9Aw > 4(1+w) after multiplication by z^T.
bool degree(const R&G,array<I,10>& z){
    I a[11][11]={},den=1;int b[10],v[10];
    for(int i=0;i<10;i++){
        b[i]=10+i;v[i]=i;a[10][i]=-1;a[i][10]=1;
        for(int j=0;j<10;j++)
            a[i][j]=(i==j?1:((G[i]>>j)&1)?14:5);
    }
    while(9*(Wide)a[10][10]<den){
        int s=-1,r=-1;
        for(int j=0;j<10;j++)if(a[10][j]<0&&(s==-1||v[j]<v[s]))s=j;
        if(s==-1)return false;
        for(int i=0;i<10;i++)if(a[i][s]>0){
            if(r<0){r=i;continue;}
            Wide d=(Wide)a[i][10]*a[r][s]-(Wide)a[r][10]*a[i][s];
            if(d<0||(d==0&&b[i]<b[r]))r=i;
        }
        assert(r>=0);
        I q=a[r][s];
        for(int i=0;i<=10;i++)if(i!=r){
            I e=a[i][s];
            for(int j=0;j<=10;j++)if(j!=s){
                Wide num=(Wide)q*a[i][j]-(Wide)e*a[r][j];
                a[i][j]=(I)(num/den);
            }
            a[i][s]=-e;
        }
        a[r][s]=den;den=q;swap(b[r],v[s]);
    }
    z.fill(0);for(int i=0;i<10;i++)if(b[i]<10)z[b[i]]=a[i][10];
    I g=0;for(I x:z){assert(x>=0);g=gcd(g,x);}assert(g>0);
    for(I& x:z)x/=g;
    I t=accumulate(z.begin(),z.end(),I(0));
    for(int i=0;i<10;i++){
        Wide h=0;for(int v=G[i];v;v&=v-1)h+=z[lo(v)];
        assert(9*h<=4*((Wide)t+z[i]));
    }
    return true;
}
int main(){
    vector<U> prev{0};
    for(int n=2;n<=10;n++){
        unordered_set<U> next; next.reserve(prev.size()*(n<9?5:15));
        int high=1<<(n-1);
        for(U c:prev){
            R a=decode(c,n-1);bool ind[512],tf[512];ind[0]=tf[0]=true;
            int deg[10];for(int i=0;i<n-1;i++)deg[i]=pc(a[i]);
            for(int x=0;x<high;x++){
                if(x){int i=lo(x),t=x&(x-1);ind[x]=ind[t]&&!(a[i]&t);
                    tf[x]=tf[t]&&ind[a[i]&t];}
                if(!tf[x])continue;
                int d=pc(x);bool ok=true;
                for(int i=0;i<n-1;i++)if(d>deg[i]+((x>>i)&1)){ok=false;break;}
                if(!ok)continue;
                R b=a;b[n-1]=x;for(int z=x;z;z&=z-1)b[lo(z)]|=high;
                R p{};int k=1;p[0]=high*2-1;refine(b,p,k);
                if(p[0]&high)next.insert(canon(b,p,k,n));
            }
        }
        prev.assign(next.begin(),next.end());
    }
    sort(prev.begin(),prev.end());assert(prev.size()==2894632);
    ofstream good("cert",ios::binary),rest("rest",ios::binary);
    int sat=0,hard=0,pass=0;
    cout<<"non-3-colorable saturated completion IDs (including joins and twins):"<<endl;
    for(U c:prev){
        R a=decode(c,10);bool s=saturated(a,10);
        if(s){sat++;if(!color(a,1023,0,0,0))cout<<c<<" ";continue;}
        if(twins(a,10)||!conn(a,10,false)||!conn(a,10,true)||color(a,1023,0,0,0))continue;
        hard++;array<I,10> z;
        if(degree(a,z)){
            good.write((char*)&c,8);good.write((char*)z.data(),80);
        }else{pass++;rest.write((char*)&c,8);}
    }
    cout<<"\nsaturated "<<sat<<" residual "<<hard<<" certified "<<hard-pass
        <<" unexcluded "<<pass<<endl;
    assert(sat==111 && hard==659633);
}
'''
with tempfile.TemporaryDirectory() as d:
    wd=Path(d)
    (wd/"e.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","e.cpp","-o","e"],cwd=d,check=True)
    subprocess.run(["./e"],cwd=d,check=True,timeout=277)
    rng=random.Random(3109)
    for name,fmt in [("cert","<Q10q"),("rest","<Q")]:
        data=(wd/name).read_bytes()
        sz=struct.calcsize(fmt)
        assert len(data)%sz==0
        print(name,"records",len(data)//sz,"sha256",hashlib.sha256(data).hexdigest())
        if data:
            print("deterministic sample", [struct.unpack_from(fmt,data,sz*k)
                  for k in rng.sample(range(len(data)//sz),min(10,len(data)//sz))])
        print("edge histogram",sorted(Counter(rec[0].bit_count()
                  for rec in struct.iter_unpack(fmt,data)).items()))
```
