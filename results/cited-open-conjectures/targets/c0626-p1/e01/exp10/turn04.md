```python
# Search the original, unbounded capacity simplex directly. In particular,
# a q-block is never discarded: it can contribute partially to a witness.
import shutil, subprocess, tempfile
from pathlib import Path

source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
using namespace std;
using C=array<int,14>;
int q,L,limit_seconds;
long long nodes=0,leaves=0;
auto started=chrono::steady_clock::now();
struct Key { uint64_t a,b; bool operator==(const Key& k)const{return a==k.a&&b==k.b;} };
struct Hash { size_t operator()(Key k)const {
    uint64_t x=k.a^(k.b*0x9e3779b97f4a7c15ULL);
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;return x^(x>>31);
}};
unordered_set<Key,Hash> seen;
Key key(const C& c){
    Key best={~0ULL,~0ULL};
    for(int swap=0;swap<2;swap++){
        array<int,7> a;
        for(int i=0;i<7;i++)a[i]=(c[i+7*swap]<<7)|c[i+7*(1-swap)];
        sort(a.begin()+1,a.begin()+4);sort(a.begin()+4,a.begin()+6);
        Key k={0,0};
        for(int i=0;i<4;i++)k.a=(k.a<<14)|a[i];
        for(int i=4;i<7;i++)k.b=(k.b<<14)|a[i];
        if(k.a<best.a||(k.a==best.a&&k.b<best.b))best=k;
    }
    return best;
}
struct Oracle{
    C c{},w{};
    int cap[7],x[7],n[6],vmin[6],vmax[6],suffixlo[7],suffixhi[7],t;
    bool dfs(int i,int rem,int lo,int hi){
        if(rem<suffixlo[i]||rem>suffixhi[i]+cap[0])return false;
        if(i==6){
            x[0]=rem;
            lo+=max(0,rem-c[0]); hi+=min(rem,c[7]);
            int r=((t%2)*(q/2)-lo)%q;if(r<0)r+=q;
            if(lo+r>hi)return false;
            for(int j=0;j<7;j++){
                int a=max(0,x[j]-c[j]),b=min(x[j],c[j+7]);
                int add=min(b-a,r);
                r-=add;w[j+7]=a+add;w[j]=x[j]-w[j+7];
            }
            return true;
        }
        int low=max(vmin[i],rem-suffixhi[i+1]-cap[0]);
        int high=min(vmax[i],rem-suffixlo[i+1]);
        low+=(vmin[i]-low)%n[i]<0 ? ((vmin[i]-low)%n[i]+n[i]) : (vmin[i]-low)%n[i];
        for(int z=low;z<=high;z+=n[i]){
            x[i]=z;
            if(dfs(i+1,rem-z,lo+max(0,z-c[i]),hi+min(z,c[i+7])))return true;
        }
        return false;
    }
    bool run(const C& box,int shave){
        int sum=0;
        for(int i=0;i<14;i++){c[i]=max(0,box[i]-shave);sum+=c[i];}
        if(sum<5*q)return false;
        for(int i=0;i<7;i++)cap[i]=c[i]+c[i+7];
        for(int i=1;i<=5;i++)n[i]=i<=3?q:q/2;
        for(t=0;t<=min(5*q,cap[6]);t++){
            x[6]=t;suffixlo[6]=suffixhi[6]=0;
            bool ok=true;
            for(int j=5;j>=1;j--){
                int m=n[j];vmin[j]=(m-(t%m))%m;
                if(vmin[j]>cap[j]){ok=false;break;}
                vmax[j]=cap[j]-(cap[j]-vmin[j])%m;
                suffixlo[j]=suffixlo[j+1]+vmin[j];
                suffixhi[j]=suffixhi[j+1]+vmax[j];
            }
            if(ok&&dfs(1,5*q-t,max(0,t-c[6]),min(t,c[13]))){
                int len=0,col=0,u=w[6]+w[13];
                for(int i=0;i<14;i++){
                    if(w[i]<0||w[i]>c[i])abort();
                    len+=w[i];if(i>=7)col+=w[i];
                }
                if(len!=5*q||(col+(q/2)*u)%q)abort();
                for(int i=1;i<=5;i++)if((w[i]+w[i+7]+u)%n[i])abort();
                return true;
            }
        }
        return false;
    }
};
bool visit(const C& c,int sum){
    if(sum<L)return false;
    if((nodes&4095)==0 && chrono::duration<double>(chrono::steady_clock::now()-started).count()>limit_seconds){
        printf("PARTIAL q=%d nodes=%lld leaf-boxes=%lld\n",q,nodes,leaves);exit(0);
    }
    Key k=key(c); if(seen.count(k))return false;
    nodes++;
    Oracle o;
    int slack=sum-L;
    if(!o.run(c,0)){
        C a=c;
        for(int&i:a){int m=min(i,slack);i-=m;slack-=m;}
        if(o.run(a,0))abort();
        printf("NO 5q-ZERO q=%d A then B:",q);for(int i:a)printf(" %d",i);
        puts("");return true;
    }
    C w=o.w;
    int lo=0,hi=min(slack+2,*max_element(c.begin(),c.end())+1);
    while(hi-lo>1){
        int m=(lo+hi)/2;
        if(o.run(c,m)){lo=m;w=o.w;}else hi=m;
    }
    bool leaf=true;
    for(int i=0;i<14;i++)if(w[i]&&c[i]-w[i]+1<=slack){
        leaf=false;C v=c;v[i]=w[i]-1;
        if(visit(v,sum-c[i]+v[i]))return true;
    }
    if(leaf)leaves++;
    if(seen.size()>=1200000)seen.clear(); // eviction affects speed only
    seen.insert(k);return false;
}
int main(int argc,char**argv){
    q=atoi(argv[1]);limit_seconds=atoi(argv[2]);L=10*q-6;
    C root; root.fill(5*q-1); // any larger entry supplies a monochromatic 5q-zero
    if(!visit(root,14*(5*q-1)))
        printf("ALL unrestricted tables excluded q=%d nodes=%lld leaf-boxes=%lld\n",q,nodes,leaves);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"cover.cpp").write_text(source)
        subprocess.run([compiler,"-O3","-std=c++17",str(p/"cover.cpp"),"-o",str(p/"cover")],check=True)
        for q,sec in [(10,82),(12,84),(14,98)]:
            subprocess.run([str(p/"cover"),str(q),str(sec)],check=True,timeout=sec+6)
else:
    # Independent sharp lower controls inside exactly the same support.
    from math import comb
    for q in (8,10,12,14,16,32):
        A=[5*q-1,q-1,q-1,q-1,q//2-1,q//2-1,0]
        B=[q-1,0,0,0,0,0,0]
        # All six nonzero types are independent basis vectors with
        # multiplicity below their order; a zero uses only copies of 0.
        assert sum(A+B)==10*q-7
        print("q, length, N_5q, N_5q after adding a zero:",
              q,sum(A+B),comb(A[0],5*q),comb(A[0]+1,5*q))
```
