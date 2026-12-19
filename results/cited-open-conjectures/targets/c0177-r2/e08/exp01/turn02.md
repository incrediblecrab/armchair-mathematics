```python
from pathlib import Path
import tempfile, subprocess, time
w = Path(tempfile.mkdtemp(prefix="p4caps_"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using H=uint64_t;
constexpr int N=16;
int n;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
H mix(H a,H b){return (a^b)*1099511628211ULL;}
struct G {
    array<U,N> a{};
    array<H,N> sig{};
    array<int,N> ord{};
    void edge(int i,int j){a[i]^=1u<<j;a[j]^=1u<<i;}
    U nb(U x) const {U r=0;while(x){r|=a[lo(x)];x&=x-1;}return r;}
    bool conn() const {U x=1;for(;;){U y=x|nb(x);if(x==y)return pc(x)==n;x=y;}}
    H key(){
        for(int i=0;i<n;++i){
            U seen=0,f=1u<<i; H h=17;
            while(f){
                seen|=f;
                U next=0;int e=0;
                for(U t=f;t;t&=t-1){U a0=a[lo(t)];next|=a0;e+=pc(f&a0);}
                h=mix(h,pc(f)*64+e);f=next&~seen;
            }
            sig[i]=h;
        }
        array<H,N> s=sig;
        for(int i=0;i<n;++i){
            array<H,3> q; int j=0;
            for(U t=a[i];t;t&=t-1)q[j++]=s[lo(t)];
            assert(j==3);
            sort(q.begin(),q.end());
            for(H b:q)sig[i]=mix(sig[i],b);
        }
        s=sig;sort(s.begin(),s.begin()+n);
        H h=37;for(int i=0;i<n;++i)h=mix(h,s[i]);return h;
    }
    void setorder(){
        int freq[N]={};for(int i=0;i<n;++i)for(int j=0;j<n;++j)freq[i]+=sig[i]==sig[j];
        U seen=0;
        for(int k=0;k<n;++k){int best=-1,score=-1000;
            for(int i=0;i<n;++i)if(!(seen>>i&1)){
                int s=32*pc(a[i]&seen)-freq[i];if(s>score)score=s,best=i;
            }
            ord[k]=best;seen|=1u<<best;
        }
    }
    bool rec(const G& b,int k,U used,U allowed[],U prev) const {
        if(k==n)return true;
        int i=ord[k];U choices=allowed[i]&~used;
        for(U t=a[i]&prev;t;t&=t-1)choices&=b.a[lo(allowed[lo(t)])];
        // Edges to all earlier neighbours are enforced. For cubic graphs a
        // bijection preserving edges also preserves nonedges.
        U save=allowed[i];
        while(choices){U bit=choices&-choices;choices-=bit;allowed[i]=bit;
            if(rec(b,k+1,used|bit,allowed,prev|(1u<<i)))return true;
        }
        allowed[i]=save;return false;
    }
    bool iso(const G& b) const {
        U allowed[N]={};
        for(int i=0;i<n;++i){for(int j=0;j<n;++j)if(sig[i]==b.sig[j])allowed[i]|=1u<<j;
            if(!allowed[i])return false;}
        return rec(b,0,0,allowed,0);
    }
};
int main(){
    vector<G> old;
    for(n=4;n<=16;n+=2){
        unordered_map<H,vector<int>> buckets;vector<G> now;
        auto add=[&](G& g){
            auto &v=buckets[g.key()];
            for(int k:v)if(now[k].iso(g))return;
            g.setorder();v.push_back(now.size());now.push_back(g);
        };
        if(n%4==0){G g;for(int s=0;s<n;s+=4)for(int i=s;i<s+4;++i)
            for(int j=i+1;j<s+4;++j)g.edge(i,j);add(g);}
        for(G g:old){
            vector<pair<int,int>> E;
            for(int i=0;i<n-2;++i)for(int j=i+1;j<n-2;++j)if(g.a[i]>>j&1)E.emplace_back(i,j);
            int x=n-2,y=n-1;
            for(auto [i,j]:E)for(auto [k,l]:E)if(i<k && i!=l && j!=k && j!=l){
                g.edge(i,j);g.edge(k,l);g.edge(x,y);
                int ends[4]={i,j,k,l};
                for(int h=1;h<=3;++h){
                    auto flip=[&](){for(int p=0;p<4;++p)g.edge(ends[p],p==0||p==h?x:y);};
                    flip();add(g);flip();
                }
                g.edge(i,j);g.edge(k,l);g.edge(x,y);
            }
        }
        int count=0;ofstream out("base"+to_string(n)+".txt");
        for(auto& g:now)if(g.conn()){
            ++count;for(int i=0;i<n;++i)out<<g.a[i]<<(i+1==n?'\n':' ');
        }
        cout<<n<<" all simple cubic "<<now.size()<<" connected "<<count<<endl;old.swap(now);
    }
}
'''
(w/'gen.cpp').write_text(src)
subprocess.run(['g++','-std=c++17','-O3','-march=native','gen.cpp','-o','gen'],cwd=w,check=True)
print("workspace",w,flush=True)
t=time.monotonic()
subprocess.run(['./gen'],cwd=w,check=True,timeout=265)
print("generation seconds",round(time.monotonic()-t,2))
```
