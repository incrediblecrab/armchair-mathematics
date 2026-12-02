```python
from pathlib import Path
import tempfile, subprocess, time

work = Path(tempfile.mkdtemp(prefix="order19-arms-"))
print("workspace:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using F=array<uint64_t,20>;
using C=array<int,20>;
int pop(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return U(1)<<i;}
struct G {
    int n=0;
    array<U,20> a{};
    void add(int u,int v){assert(u!=v && !(a[u]&bit(v)));a[u]|=bit(v);a[v]|=bit(u);}
    void del(int u,int v){assert(a[u]&bit(v));a[u]^=bit(v);a[v]^=bit(u);}
    U next(U s)const{U r=0;while(s){r|=a[lo(s)];s&=s-1;}return r;}
    bool noncut(int u)const{
        U allow=(bit(n)-1)^bit(u), f=allow&-allow, seen=f;
        while(f){f=next(f)&allow&~seen;seen|=f;}
        return seen==allow;
    }
    F fingerprints()const{
        F k{};
        for(int i=0;i<n;++i){
            U f=bit(i), seen=f; uint64_t h=1;
            while(f){h=(h^pop(f))*1099511628211ULL;f=next(f)&~seen;seen|=f;}
            k[i]=h;
        }
        return k;
    }
    string text()const{
        string s;
        for(int u=0;u<n;++u)for(U t=a[u]&~(bit(u+1)-1);t;t&=t-1){
            s+=char('A'+u);s+=char('A'+lo(t));
        }
        return s;
    }
};
template<class K> int ranks(const K& k,int n,C& c){
    C ix;for(int i=0;i<n;++i)ix[i]=i;
    sort(ix.begin(),ix.begin()+n,[&](int i,int j){return k[i]<k[j];});
    int nc=1;c[ix[0]]=0;
    for(int j=1;j<n;++j){nc+=k[ix[j]]!=k[ix[j-1]];c[ix[j]]=nc-1;}
    return nc;
}
void canon_rec(const G& g,C c,int nc,string& best){
    int n=g.n;
    while(nc<n){
        array<U,20> k;
        for(int i=0;i<n;++i){
            int p[3]={0,0,0},l=0;
            for(U t=g.a[i];t;t&=t-1)p[l++]=1+c[lo(t)];
            if(p[1]<p[0])swap(p[0],p[1]);if(p[2]<p[1])swap(p[1],p[2]);
            if(p[1]<p[0])swap(p[0],p[1]);
            k[i]=(c[i]<<15)|(p[0]<<10)|(p[1]<<5)|p[2];
        }
        int nc2=ranks(k,n,c);if(nc==nc2)break;nc=nc2;
    }
    if(nc==n){
        string s((n*(n-1)/2+7)/8,0);
        for(int i=0;i<n;++i)for(U t=g.a[i]&~(bit(i+1)-1);t;t&=t-1){
            int x=c[i],y=c[lo(t)];if(x>y)swap(x,y);
            int k=y*(y-1)/2+x;s[k/8]=char((unsigned char)s[k/8]|(1u<<(k%8)));
        }
        if(best.empty()||s<best)best=s;
        return;
    }
    C sz{};for(int i=0;i<n;++i)++sz[c[i]];
    int j=-1;for(int i=0;i<nc;++i)if(sz[i]>1&&(j<0||sz[i]<sz[j]))j=i;
    for(int i=0;i<n;++i)if(c[i]==j){C d=c;d[i]=nc;canon_rec(g,d,nc+1,best);}
}
string canon(const G& g,const F& fp){
    C c;int nc=ranks(fp,g.n,c);string s;canon_rec(g,c,nc,s);return s;
}
G subdiv(G g,int u,int v){
    int p=g.n++;g.del(u,v);g.add(u,p);g.add(v,p);return g;
}
string name(int n){return "graphs"+to_string(n)+".txt";}
vector<G> load(int n){
    vector<G> gs;if(n<4)return gs;
    ifstream f(name(n));assert(f);
    string s;while(f>>s){
        G g;g.n=n;
        for(size_t i=0;i<s.size();i+=2)g.add(s[i]-'A',s[i+1]-'A');
        gs.push_back(g);
    }
    return gs;
}
// Only keep maximal invariant (fingerprint of deleted vertex, fingerprint of
// remaining degree-two neighbor) among connected, simple inverse reductions.
bool maximal(const G& g,const F& k,int x,int w){
    const auto target=make_pair(k[x],k[w]);
    for(int y=0;y<g.n;++y)if(k[y]>=k[x]){
        for(U t=g.a[y];t;t&=t-1){
            int z=lo(t);
            if(make_pair(k[y],k[z])<=target)continue;
            U pair=g.a[y]^bit(z);int u=lo(pair),v=lo(pair&(pair-1));
            if(g.a[u]&bit(v))continue;
            if(g.noncut(y))return false;
            break;
        }
    }
    return true;
}
int main(int argc,char** argv){
    int n=stoi(argv[1]);ofstream out(name(n));assert(out);
    uint64_t count=0,raw=0;
    auto put=[&](const G& g){
        assert(g.n==n);
        for(int i=0;i<n;++i)assert(pop(g.a[i])==3-((n%2)&&i==n-1));
        out<<g.text()<<'\n';++count;
    };
    if(n==4){
        G g;g.n=4;for(int i=0;i<4;++i)for(int j=0;j<i;++j)g.add(i,j);
        put(g);
    }else if(n%2){
        for(const G& g:load(n-1)){
            unordered_set<string> seen;
            for(int i=0;i<g.n;++i)for(U t=g.a[i]&~(bit(i+1)-1);t;t&=t-1){
                G h=subdiv(g,i,lo(t));++raw;
                if(seen.insert(canon(h,h.fingerprints())).second)put(h);
            }
        }
        for(G g:load(n-2)){
            int a=g.n-1,b=g.n++,p=g.n++,y=lo(g.a[a]);
            g.del(a,y);g.add(b,y);g.add(a,b);g.add(a,p);g.add(b,p);put(g);
        }
        for(G g:load(n-4)){
            int r=g.n-1,x=g.n++,a=g.n++,b=g.n++,p=g.n++;
            g.add(r,x);g.add(x,a);g.add(x,b);g.add(a,b);g.add(a,p);g.add(b,p);put(g);
        }
    }else{
        unordered_set<string> seen;
        for(const G& g:load(n-1)){
            int w=g.n-1;
            for(int i=0;i<w;++i)for(U t=g.a[i]&~(bit(i+1)-1)&~bit(w);t;t&=t-1){
                G h=subdiv(g,i,lo(t));int x=h.n-1;h.add(x,w);++raw;
                if(!h.noncut(x))continue;
                F k=h.fingerprints();
                if(maximal(h,k,x,w)&&seen.insert(canon(h,k)).second)put(h);
            }
        }
    }
    cout<<n<<" "<<count<<" "<<raw<<endl;
}
'''
(work/"gen.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=work,check=True)
known = {4:1, 6:2, 8:5, 10:19, 12:85, 14:509, 15:7618,
         16:4060, 17:74676+1+8457, 18:41301}
print("order, nonisomorphic representatives, raw edge augmentations, seconds",flush=True)
for n in range(4,19):
    start=time.monotonic()
    line=subprocess.check_output([str(work/"gen"),str(n)],cwd=work,text=True).strip()
    print(line, round(time.monotonic()-start,2),flush=True)
    if n in known:
        assert int(line.split()[1])==known[n], (n,line,known[n])
```
