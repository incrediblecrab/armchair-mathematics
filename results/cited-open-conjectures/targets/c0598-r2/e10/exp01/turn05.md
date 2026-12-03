```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_set>
#include <vector>
#include <chrono>
using namespace std;
using U=unsigned;
using V=uint64_t;
struct G{U a[17]={};};
int wt(U x){return __builtin_popcount(x);}
int ix(U x){return __builtin_ctz(x);}
U b(int i){return 1u<<i;}
#define LOOP(s,m) for(U s=(m);s;s&=s-1)
G add(G g,int n,U t){LOOP(s,t)g.a[ix(s)]|=b(n);g.a[n]=t;return g;}
bool tail(const G&g,int v,U f,int k){
    U a=g.a[v]&f;if(k==1)return a;
    LOOP(s,a)if(tail(g,ix(s),f&~g.a[v],k-1))return true;
    return false;
}
bool p6(const G&g,int w){
    U f=b(w)-1;
    if(tail(g,w,f,5))return true;
    LOOP(s,g.a[w]){
        int t=ix(s);U ft=f&~(g.a[t]|b(t));
        if(tail(g,w,ft,4))return true;
        LOOP(q,g.a[t]&f&~g.a[w])
            if(tail(g,w,ft&~(g.a[ix(q)]|b(ix(q))),3))return true;
    }
    return false;
}
using Key=pair<V,V>;
struct Hash{size_t operator()(const Key&k)const{
    V z=k.first*0x9e3779b97f4a7c15ULL+k.second;
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    return z^(z>>27);
}};
Key canon(const G&g,int n,array<U,16> c,int nc){
    for(int p=0;p<nc;++p){
        U P=c[p];array<U,16>a{};int m=0;
        for(int j=0;j<nc;++j){
            if(wt(c[j])==1){a[m++]=c[j];continue;}
            U bucket[16]={};
            LOOP(s,c[j])bucket[wt(g.a[ix(s)]&P)]|=s&-s;
            for(int k=0;k<=wt(P);++k)if(bucket[k])a[m++]=bucket[k];
        }
        if(m!=nc){c=a;nc=m;p=-1;}
    }
    if(nc==n){
        Key r{0,0};
        for(int j=1;j<n;++j)for(int i=0;i<j;++i){
            r.first=(r.first<<1)|(r.second>>63);
            r.second=(r.second<<1)|bool(g.a[ix(c[j])]&c[i]);
        }
        return r;
    }
    int z=-1;
    for(int i=0;i<nc;++i)if(wt(c[i])>1&&(z<0||wt(c[i])<wt(c[z])))z=i;
    Key best{~V(0),~V(0)};U prev=0;
    LOOP(s,c[z]){
        int x=ix(s);bool eq=false;
        LOOP(q,prev)if(!((g.a[x]^g.a[ix(q)])&~(b(x)|b(ix(q))))){eq=true;break;}
        if(eq)continue;
        prev|=b(x);auto a=c;
        for(int i=nc;i>z;--i)a[i]=a[i-1];
        a[z]=b(x);a[z+1]^=b(x);
        best=min(best,canon(g,n,a,nc+1));
    }
    return best;
}
U comp(const G&g,U s){
    U t=s&-s,f=t;while(f){U u=0;LOOP(q,f)u|=g.a[ix(q)];f=u&s&~t;t|=f;}
    return t;
}
bool easy(const G&g,U c){
    while(wt(c)>1){
        U del=0;
        LOOP(s,c){
            int x=ix(s);U cx=(b(x)|g.a[x])&c;
            LOOP(q,cx&~b(x)){
                int y=ix(q);
                if(!(cx&~(b(y)|g.a[y]))){del=b(x);break;}
            }
            if(del)break;
        }
        if(!del)return false;
        c^=del;
    }
    return true;
}
bool guardwins(const G&g,int n){
    for(int i=0;i<n;++i){
        U r=(b(n)-1)&~(g.a[i]|b(i));
        while(r){U c=comp(g,r);if(!easy(g,c))break;r^=c;}
        if(!r)return true;
    }
    return false;
}
bool two(const G&g,int n,int nr){
    U f=b(nr)-1,C[17],W[17][17],B[17][17],M[17][17];
    for(int i=0;i<n;++i)C[i]=g.a[i]|b(i);
    for(int i=0;i<n;++i)for(int j=0;j<n;++j){
        W[i][j]=(C[i]|C[j])&f;if(W[i][j]==f)return true;
    }
    for(;;){
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U bad=f^W[i][j],spread=bad;
            LOOP(s,bad)spread|=C[ix(s)];
            B[i][j]=f&~spread;
        }
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U v=0;LOOP(s,C[i])v|=B[ix(s)][j];M[i][j]=v;
        }
        bool ch=false;
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            U v=W[i][j];LOOP(s,C[j])v|=M[i][ix(s)];
            if(v==f)return true;
            ch|=v!=W[i][j];W[i][j]=v;
        }
        if(!ch)return false;
    }
}
int res=0,np=0,ng=0,live=0;
void screen(const G&g){
    if(guardwins(g,14)||two(g,14,14))return;
    ++res;
    bool ok=false;
    for(U t=1;t<b(14);++t)if(wt(t)<=7){
        G x=add(g,14,t),y=add(x,15,b(14));
        if(p6(x,14)||p6(y,15))continue;
        ++np;ok=true;
        if(!two(y,16,14)){
            ++live;printf("survivor %u H:",t);
            for(int i=0;i<14;++i)printf(" %u",g.a[i]);puts("");
        }
    }
    ng+=ok;
}
int main(int argc,char**argv){
    int D=atoi(argv[1]),last=atoi(argv[2]);
    vector<G> layer(1);
    auto start=chrono::steady_clock::now();
    for(int n=1;n<last;++n){
        vector<G> next;unordered_set<Key,Hash> seen;
        for(const G&g:layer){
            U all=b(n)-1,allow=0,noncut=0;
            int ds[16],mind=15;
            for(int i=0;i<n;++i){
                ds[i]=wt(g.a[i]);if(ds[i]<D)allow|=b(i);
                U r=all^b(i);
                if(comp(g,r)==r){noncut|=b(i);mind=min(mind,ds[i]);}
            }
            for(int d=1;d<=min({n,D,mind+1});++d){
                U req=0;
                LOOP(q,noncut)if(ds[ix(q)]<d)req|=q&-q;
                if((req&~allow)||wt(req)>d)continue;
                auto gen=[&](auto&&self,U a,int k,U s)->void{
                    if(k){
                        while(wt(a)>=k){U v=a&-a;a^=v;self(self,a,k-1,s|v);}
                        return;
                    }
                    G x=add(g,n,s);if(p6(x,n))return;
                    array<U,16> c{};c[0]=b(n+1)-1;
                    if(!seen.insert(canon(x,n+1,c,1)).second)return;
                    if(n+1==14)screen(x);else if(n+1<last)next.push_back(x);
                };
                gen(gen,allow&~req,d-wt(req),req);
            }
        }
        layer.swap(next);
        printf("D=%d n=%d catalog=%zu time=%.2f\n",D,n+1,seen.size(),
               chrono::duration<double>(chrono::steady_clock::now()-start).count());
        fflush(stdout);
    }
    printf("two-resistant %d with-path-compatible %d compatible-footprints %d mobile-resistant %d\n",res,ng,np,live);
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"cat.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"cat.cpp"),"-o",str(p/"cat")],check=True)
    subprocess.run([str(p/"cat"),"5","14"],check=True)
    subprocess.run([str(p/"cat"),"6","10"],check=True)
```
