```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# One verified matrix deals with both orientations: if its k columns on
# each translate of P are independent, its row space projects bijectively
# there, and its orthogonal complement projects bijectively on each
# complementary translate. Test every affine orbit on the smaller side.
src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <cstdint>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint32_t;
int lb(U x){return __builtin_ctz(x);}
int parity(U x){return __builtin_parity(x);}
U rot(U x,int h){return ((x<<1)&((1u<<h)-1))|(x>>(h-1));}
vector<U> shifts(U x,int h){
    vector<U> v;
    U z=x; do{v.push_back(z);z=rot(z,h);}while(z!=x);
    return v;
}
vector<U> reps(int h,int k){
    U q=1u<<h;
    vector<unsigned char> seen(q);
    vector<U> out;
    long long covered=0,expected=1;
    for(int i=1;i<=k;i++)expected=expected*(h-i+1)/i;
    for(U p=(1u<<k)-1;p<q;){
        if(!seen[p]){
            out.push_back(p);
            for(int u=1;u<h;u++)if(gcd(u,h)==1){
                U z=0;
                for(U y=p;y;y&=y-1)z|=1u<<(lb(y)*u%h);
                if(seen[z])continue;
                U v=z;do{assert(!seen[v]);seen[v]=1;covered++;v=rot(v,h);}while(v!=z);
            }
        }
        U l=p&-p,z=p+l;p=z|(((p^z)>>2)/l);
    }
    assert(covered==expected);
    return out;
}
vector<vector<U>> cycles(int h,int k){
    vector<vector<U>> a;
    for(U p=(1u<<k)+1;p<(2u<<k);p+=2){
        vector<U> c;
        U v=1;
        for(int i=0;i<h;i++){
            c.push_back(v);v<<=1;
            if(v>>k)v^=p;
        }
        if(v==1)a.push_back(c);
    }
    return a;
}
bool basis(U p,const vector<U>& c){
    U piv[24]={};
    for(;p;p&=p-1){
        U v=c[lb(p)];
        while(v && piv[lb(v)])v^=piv[lb(v)];
        if(!v)return false;
        piv[lb(v)]=v;
    }
    return true;
}
mt19937 rng(160031);
struct Instance{
    int h,k,L,deg[24]={},adj[24][24],order[24];
    U K;
    vector<U> H,c;
    Instance(int h,int k,U p):h(h),k(k),K(1u<<k),H(shifts(p,h)),c(h){
        L=H.size();
        for(int j=0;j<L;j++)for(U x=H[j];x;x&=x-1){
            int i=lb(x);adj[i][deg[i]++]=j;
        }
        int z=0;
        for(U x=p;x;x&=x-1)order[z++]=lb(x);
        for(U x=((1u<<h)-1)^p;x;x&=x-1)order[z++]=lb(x);
        assert(z==h);
    }
    bool check(const vector<U>& a){
        for(U x:H)if(!basis(x,a))return false;
        return true;
    }
    bool trial(){
        shuffle(order+k,order+h,rng);
        U dual[24][12];
        int dim[24];
        for(int j=0;j<L;j++){
            dim[j]=k;
            for(int l=0;l<k;l++)dual[j][l]=1u<<l;
        }
        for(int z=0;z<h;z++){
            int i=order[z],n=deg[i],*js=adj[i];
            U v=0;
            if(z<k)v=1u<<z;
            else{
                U eq[12]={},free=K-1;
                for(int t=0;t<n;t++){
                    int j=js[t];
                    if(dim[j]!=1)continue;
                    U e=dual[j][0]|K;
                    while((e&(K-1)) && eq[lb(e)])e^=eq[lb(e)];
                    if(e==K)return false;
                    if(e){eq[lb(e)]=e;free^=e&-e;}
                }
                U start=rng()&free,sub=0;
                do{
                    U a=start^sub;
                    for(int l=k-1;l>=0;l--)
                        if(eq[l] && parity(eq[l]&(a|K)))a|=1u<<l;
                    bool ok=true;
                    for(int t=0;t<n && ok;t++){
                        int j=js[t];
                        if(dim[j]==1)continue;
                        bool hit=false;
                        for(int l=0;l<dim[j] && !hit;l++)hit=parity(a&dual[j][l]);
                        ok=hit;
                    }
                    if(ok){v=a;break;}
                    sub=(sub-free)&free;
                }while(sub);
                if(!v)return false;
            }
            c[i]=v;
            for(int t=0;t<n;t++){
                int j=js[t],l=0;
                while(l<dim[j] && !parity(v&dual[j][l]))l++;
                assert(l<dim[j]);
                U u=dual[j][l];
                dual[j][l]=dual[j][--dim[j]];
                for(l=0;l<dim[j];l++)if(parity(v&dual[j][l]))dual[j][l]^=u;
            }
        }
        assert(check(c));
        return true;
    }
};
int main(){
    long long all=0,cy=0,gr=0,missing=0;
    auto begin=chrono::steady_clock::now();
    for(int h=2;h<=24;h++){
        int tot=0,cyh=0,grh=0,miss=0,mx=0;
        for(int k=1;2*k<=h;k++){
            auto cc=cycles(h,k);
            int mult=k*2==h?1:2;
            auto pp=reps(h,k);
            vector<U> left;
            for(U p:pp){
                Instance s(h,k,p);
                tot+=mult;
                bool ok=false;
                for(auto& c:cc)if(basis(p,c)){
                    assert(s.check(c));cyh+=mult;ok=true;break;
                }
                if(ok)continue;
                for(int trial=1;trial<=80;trial++)if(s.trial()){
                    grh+=mult;mx=max(mx,trial);ok=true;break;
                }
                if(!ok){left.push_back(p);miss+=mult;}
            }
            if(!left.empty()){
                printf("UNRESOLVED h=%d k=%d small_side_masks:",h,k);
                for(U x:left)printf(" %u",x);
                puts("");fflush(stdout);
            }
        }
        assert(tot==cyh+grh+miss);
        printf("h=%d oriented_orbits=%d cyclic=%d arbitrary=%d unresolved=%d max_trial=%d elapsed=%.1f\n",
               h,tot,cyh,grh,miss,mx,chrono::duration<double>(chrono::steady_clock::now()-begin).count());
        fflush(stdout);
        all+=tot;cy+=cyh;gr+=grh;missing+=miss;
    }
    printf("TOTAL nonempty proper B: %lld cyclic=%lld arbitrary=%lld unresolved=%lld\n",all,cy,gr,missing);
}
'''
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"bases.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    str(path/"bases.cc"), "-o", str(path/"bases")], check=True)
    subprocess.run([str(path/"bases")], check=True)
```
