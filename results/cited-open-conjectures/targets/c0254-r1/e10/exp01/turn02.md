```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="arm21-", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
constexpr int N=24;
int first(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
U bit(int x){return U(1)<<x;}
struct G {
    int n=0;
    array<U,N> a{};
    void add(int x,int y){
        assert(x!=y && !(a[x]&bit(y)));
        a[x]|=bit(y); a[y]|=bit(x);
    }
    void del(int x,int y){
        assert(a[x]&bit(y));
        a[x]^=bit(y); a[y]^=bit(x);
    }
    vector<pair<int,int>> edges()const{
        vector<pair<int,int>> e;
        for(int i=0;i<n;i++)
            for(U q=a[i]&~(bit(i+1)-1);q;q&=q-1) e.emplace_back(i,first(q));
        return e;
    }
    int port()const{
        for(int i=0;i<n;i++) if(pop(a[i])==2) return i;
        return -1;
    }
};
using Colors=array<int,N>;
using Sigs=array<uint64_t,N>;
int rank_sigs(int n,const Sigs& sig,Colors& c){
    array<int,N> ix;
    for(int i=0;i<n;i++) ix[i]=i;
    sort(ix.begin(),ix.begin()+n,[&](int i,int j){return sig[i]<sig[j];});
    int k=0;
    for(int j=0;j<n;j++){
        if(j && sig[ix[j-1]]!=sig[ix[j]]) ++k;
        c[ix[j]]=k;
    }
    return k+1;
}
string encode(const G& g,const Colors& c){
    string s(3*g.n,'_');
    for(int i=0;i<g.n;i++){
        int pos=3*c[i];
        for(U q=g.a[i];q;q&=q-1) s[pos++]=char('A'+c[first(q)]);
        sort(s.begin()+3*c[i],s.begin()+pos);
    }
    return s;
}
G decode(const string& s){
    G g; g.n=s.size()/3; assert(s.size()==size_t(3*g.n));
    for(int i=0;i<g.n;i++) for(int j=0;j<3;j++){
        char h=s[3*i+j]; if(h!='_') g.a[i]|=bit(h-'A');
    }
    return g;
}
void canon_rec(const G& g,Colors c,int k,string& best){
    Sigs sig{};
    while(k<g.n){
        for(int i=0;i<g.n;i++){
            int t[3]={0,0,0},m=0;
            for(U q=g.a[i];q;q&=q-1)t[m++]=1+c[first(q)];
            if(t[0]>t[1])swap(t[0],t[1]);
            if(t[1]>t[2])swap(t[1],t[2]);
            if(t[0]>t[1])swap(t[0],t[1]);
            sig[i]=(((c[i]*32+t[0])*32+t[1])*32+t[2]);
        }
        int j=rank_sigs(g.n,sig,c);
        if(k==j)break;
        k=j;
    }
    if(k==g.n){
        string s=encode(g,c);
        if(best.empty()||s<best)best=move(s);
        return;
    }
    array<U,N> cell{};
    for(int i=0;i<g.n;i++)cell[c[i]]|=bit(i);
    int h=-1;
    for(int i=0;i<k;i++)if(pop(cell[i])>1 && (h<0||pop(cell[i])<pop(cell[h])))h=i;
    U seen=0;
    for(U q=cell[h];q;q&=q-1){
        int v=first(q);
        bool twin=false;
        for(U r=seen;r;r&=r-1){
            int w=first(r);
            if(!((g.a[v]^g.a[w])&~(bit(v)|bit(w)))){twin=true;break;}
        }
        if(twin)continue;
        seen|=bit(v);
        Colors d=c;
        for(int i=0;i<g.n;i++)if(c[i]>h||(c[i]==h && i!=v))++d[i];
        canon_rec(g,d,k+1,best);
    }
}
string canon(const G& g){
    Sigs sig{};
    for(int i=0;i<g.n;i++){
        U reached=bit(i),layer=g.a[i];
        uint64_t z=0;
        while(layer){
            z=z*32+pop(layer);
            reached|=layer;
            U next=0;
            for(U q=layer;q;q&=q-1)next|=g.a[first(q)];
            layer=next&~reached;
        }
        // Shell counts are only a refinement seed; mixing collisions are harmless.
        sig[i]=z*4+pop(g.a[i]);
    }
    Colors c{};
    int k=rank_sigs(g.n,sig,c);
    string s;canon_rec(g,c,k,s);return s;
}
vector<G> readg(char kind,int n){
    vector<G> a;
    if(n<(kind=='K'?4:5))return a;
    ifstream f(string(1,kind)+to_string(n));
    if(!f){cerr<<"missing "<<kind<<n<<endl;exit(2);}
    string s;while(f>>s)a.push_back(decode(s));
    return a;
}
G disjoint(const G& a,const G& b){
    G g=a;g.n+=b.n;assert(g.n<N);
    for(int i=0;i<b.n;i++)g.a[a.n+i]=b.a[i]<<a.n;
    return g;
}
template<class Emit> void arms(int n,Emit emit){
    // Suppress a nontriangle port.
    for(const G& a:readg('K',n-1))for(auto [x,y]:a.edges()){
        G g=a;int p=g.n++;g.del(x,y);g.add(x,p);g.add(y,p);emit(g);
    }
    // A triangle at the port contracts to a smaller arm if the outside ends differ.
    for(const G& a:readg('A',n-2)){
        int p=a.port(),x=first(a.a[p]),y=first(a.a[p]^bit(x));
        G g=a;int u=g.n++,v=g.n++;
        g.del(p,x);g.del(p,y);g.add(x,u);g.add(y,v);
        g.add(p,u);g.add(p,v);g.add(u,v);emit(g);
    }
    // Otherwise the triangle is in a pendant diamond; the far tip meets the old port.
    for(const G& a:readg('A',n-4)){
        G g=a;int p=a.port(),b=g.n++,x=g.n++,y=g.n++,r=g.n++;
        g.add(p,b);g.add(b,x);g.add(b,y);g.add(x,y);g.add(x,r);g.add(y,r);emit(g);
    }
}
template<class Emit> void kernels(int n,Emit emit,int shard,int mod){
    if(n==4){
        if(!shard){
            G g;g.n=4;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.add(i,j);
            emit(g);
        }
        return;
    }
    // Invert deletion of a nonbridge and suppression of both ends.
    auto prev=readg('K',n-2);
    for(int t=shard;t<int(prev.size());t+=mod){
        const G& a=prev[t];auto e=a.edges();
        for(int i=0;i<int(e.size());i++)for(int j=0;j<i;j++){
            auto [x,y]=e[i];auto [v,w]=e[j];
            G g=a;int p=g.n++,q=g.n++;g.del(x,y);g.del(v,w);
            g.add(x,p);g.add(y,p);g.add(v,q);g.add(w,q);g.add(p,q);emit(g);
        }
    }
    auto small=readg('K',n-4);
    for(int t=shard;t<int(small.size());t+=mod){
        const G& a=small[t];
        for(auto [u,v]:a.edges()){
            G g=a;int x=g.n++,y=g.n++,p=g.n++,q=g.n++;
            g.del(u,v);g.add(u,x);g.add(v,y);
            g.add(x,p);g.add(x,q);g.add(y,p);g.add(y,q);g.add(p,q);emit(g);
        }
    }
    // Cutting a bridge yields two connected simple arms.
    for(int m=5;m<=n-m;m+=2){
        auto left=readg('A',m),right=readg('A',n-m);
        for(int i=shard;i<int(left.size());i+=mod)
            for(int j=(m==n-m?i:0);j<int(right.size());j++){
                G g=disjoint(left[i],right[j]);
                g.add(left[i].port(),m+right[j].port());emit(g);
            }
    }
}
#ifndef DRIVER
int main(int argc,char** argv){
    char kind=argv[1][0];int n=stoi(argv[2]);
    set<string> names;long long emitted=0;
    auto save=[&](const G& g){
        assert(g.n==n);++emitted;names.insert(canon(g));
    };
    if(kind=='A')arms(n,save);else kernels(n,save,0,1);
    ofstream f(string(1,kind)+to_string(n));
    for(const string& s:names)f<<s<<'\n';
    f.close();assert(f);
    cout<<kind<<n<<" labeled constructions "<<emitted<<" distinct "<<names.size()<<endl;
}
#endif
'''
(work/"gen.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-mpopcnt","gen.cpp","-o","gen"],cwd=work,check=True)
known = {4:1,6:2,8:5,10:19,12:85,14:509,16:4060}
for n in range(4,17):
    kind = "A" if n%2 else "K"
    line = subprocess.check_output(["./gen",kind,str(n)],cwd=work,text=True).strip()
    print(line,flush=True)
    if kind=="K":
        assert int(line.split()[-1])==known[n]
```
