```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import shutil

# Exhaust every radius-two middle neighbourhood, including flip pairs for which
# neither intermediate middle avoids. Distinguish failures of one-sided
# extension from conflicts that arise only when the two endpoints are combined.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=uint64_t;
using G=array<U,39>;
const int n=37, INF=10000;
U bit(int i){return U(1)<<i;}
U low(int i){return bit(i)-1;}
int take(U &s){int i=__builtin_ctzll(s);s&=s-1;return i;}
int pc(U s){return __builtin_popcountll(s);}
struct Branch{int cost=INF,b=-2,x=0,y=0,xy=0;U F=0,Y=0;};
struct Result{Branch joint,compatible;bool xok=false,yok=false;};

Result eval(const G &r){
    U F=0,D=0; G B{},A{};
    for(int i=0;i<n;i++) A[i]=B[i]=low(n)&~low(i+1)&~r[i];
    for(int s=3;s<=7;s++){
        if(s%2){
            U acc=0;
            for(int i=n-1;i>=0;i--){
                U old=A[i]; A[i]=acc&B[i];acc|=old;
                if(s==5 && A[i]) D|=bit(i);
                if(s==7 && A[i]) return {};
            }
        }else for(int i=0;i<n;i++){
            U v=A[i]; A[i]=B[i]&(-((v&-v)<<1));
            if(s==6)F|=A[i];
        }
    }
    G p=r,p5{},p6{};
    for(int s=3;s<=7;s++){
        for(int i=0;i<n;i++){
            U v=0;for(U h=p[i];h;)v|=r[take(h)];
            if(s==7 && (v&r[i]))return {};
            p[i]=v;
        }
        if(s==5)p5=p;
        if(s==6)p6=p;
    }
    Result a;
    int x=0;
    for(U t=F;t;)x+=pc(p6[take(t)]&F);
    a.xok=!x;
    auto branch=[&](int b,U Y){
        int y=0,xy=0;
        for(U t=Y;t;)y+=pc(p6[take(t)]&Y);
        if(!y)a.yok=true;
        if(b>=0)for(U t=F;t;)xy+=pc(p5[take(t)]&Y);
        Branch z{x+y+xy,b,x,y,xy,F,Y};
        if(z.cost<a.joint.cost)a.joint=z;
        if(!x && !y && z.cost<a.compatible.cost)a.compatible=z;
    };
    branch(-1,D);
    for(U t=D;t;){int b=take(t);branch(b,low(b)|(D&~low(b+1)));}
    // A red-xy case with b outside D has Y containing D. It cannot
    // improve on blue xy, either jointly or as a one-sided y-extension.
    return a;
}
G extend(const G &r,Branch z){
    G g{};g[0]=(z.F<<1)|(z.b>=0?bit(38):0);
    for(int i=0;i<n;i++)g[i+1]=(r[i]<<1)|((z.Y&bit(i))?bit(38):0);
    return g;
}

G parent(int p){
    int N=p?39:38;G g{};
    for(int i=0;i<N;i++)for(int j=i+6;j<N;j++)g[i]|=bit(j);
    auto f=[&](int i,initializer_list<int> js){for(int j:js)g[i-1]^=bit(j-1);};
    if(p<2){
        int a=36+p;
        f(1,{a,a+1});f(2,{8,9});f(3,{9});f(4,{7,8,9,a,a+1});
        f(5,{7,8,9,10,a,a+1});
        if(!p){f(31,{36,38});f(32,{36,37,38});f(33,{36,37});}
        else {f(28,{34});f(31,{39});f(32,{37,39});
              f(33,{37,38,39});f(34,{37,38});}
    }else{
        f(1,{7,8,9,10,11});f(2,{7,37,38});f(3,{7,8,37,38});f(4,{10});
        f(5,{7,8,9,10,37,38});f(6,{8,9,10,11,37,38});
        f(32,{37,39});f(33,{37,38,39});f(34,{37,38});
    }
    return g;
}
G restrict_to(const G &g,int N,int a,int b){
    vector<int> v;
    for(int i=0;i<N;i++)if(i!=a && i!=b)v.push_back(i);
    G q{};
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        if(g[v[i]]&bit(v[j]))q[i]|=bit(j);
    return q;
}

struct Counts{
    long long tested=0,cls[4]{},bestcount=0,bothcount=0;
    int best=INF,both=INF;
};
struct Record{
    G g{};Branch z{};int p=-1,a=-1,b=-1,t=-1,s=-1;
};
vector<pair<int,int>> E;
void verify(const char *label,const Record &rec){
    if(rec.p<0){cout<<label<<": no eligible middle"<<endl;return;}
    auto g=rec.g;auto z=rec.z;
    cout<<label<<" parent (0=38, 1=39, 2=score3), deleted, flips in [37]: "
        <<rec.p<<" "<<rec.a+1<<" "<<rec.b+1;
    for(int k:{rec.t,rec.s})if(k>=0)cout<<" ("<<E[k].first+1<<","<<E[k].second+1<<")";
    cout<<"; x,y,xy scores "<<z.x<<" "<<z.y<<" "<<z.xy<<"; xy/b "
        <<(z.b<0?"blue":to_string(z.b+1))<<endl;
    int re=0;long long total=0,red=0,blue=0;
    auto R=[&](int i,int j){return bool(g[i]&bit(j));};
    cout<<"toggles";
    for(int i=0;i<39;i++){
        bool head=false;re+=pc(g[i]);
        for(int j=i+1;j<39;j++)if(R(i,j)!=(j-i>=6)){
            if(!head)cout<<"; "<<i+1<<":";
            head=true;cout<<" "<<j+1;
        }
    }
    cout<<endl;
    for(int a=0;a<39;a++)for(int b=a+1;b<39;b++)for(int c=b+1;c<39;c++)
    for(int d=c+1;d<39;d++)for(int e=d+1;e<39;e++)
    for(int f=e+1;f<39;f++)for(int h=f+1;h<39;h++){
        total++;
        if(R(a,b)&&R(b,c)&&R(c,d)&&R(d,e)&&R(e,f)&&R(f,h)&&R(a,h)){
            if(red<6)cout<<"red "<<a+1<<" "<<b+1<<" "<<c+1<<" "<<d+1
                         <<" "<<e+1<<" "<<f+1<<" "<<h+1<<endl;
            red++;
        }
        blue+=!(R(a,h)||R(b,h)||R(b,f)||R(c,f)||R(c,e)||R(d,e));
    }
    cout<<"red edges, septuples, MC7, AP7: "<<re<<" "<<total<<" "<<red<<" "<<blue<<endl;
    if(total!=15380937 || blue || ((red==0)!=(z.cost==0)))exit(4);
}
int main(){
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)E.emplace_back(i,j);
    map<G,tuple<int,int,int>> seeds;
    for(int p=0;p<2;p++){
        int N=38+p;G g=parent(p);
        for(int a=0;a<N;a++)for(int b=(p?a+1:-1);b<(p?N:0);b++){
            if(p){
                auto hit=[&](U s){return s&(bit(a)|bit(b));};
                if(!hit(low(34)^low(27)) || !hit((low(36)^low(30))|bit(38)))continue;
            }
            seeds.emplace(restrict_to(g,N,a,b),make_tuple(p,a,b));
        }
    }
    if(seeds.size()!=140)return 2;
    G champion=restrict_to(parent(2),39,0,38);
    if(eval(champion).joint.cost!=3 || !seeds.emplace(champion,make_tuple(2,0,38)).second)return 3;
    Counts ct[2][3];Record record[2][2];int best[2][2]={{INF,INF},{INF,INF}};
    int seedBoth[2][3]{};
    for(auto &entry:seeds){
        auto [p,a,b]=entry.second;
        int group=p==2;
        G r=entry.first;
        bool foundBoth[3]{};
        auto visit=[&](int d,int t,int s){
            auto &c=ct[group][d];c.tested++;
            auto res=eval(r);
            if(res.joint.cost==INF)return;
            c.cls[int(res.xok)+2*int(res.yok)]++;
            if(res.compatible.cost!=INF)foundBoth[d]=true;
            for(int kind=0;kind<2;kind++){
                auto z=kind?res.compatible:res.joint;
                if(z.cost==INF)continue;
                int &v=kind?c.both:c.best;auto &k=kind?c.bothcount:c.bestcount;
                if(z.cost<v){v=z.cost;k=0;}
                if(z.cost==v)k++;
                if(z.cost<best[group][kind]){
                    best[group][kind]=z.cost;
                    record[group][kind]={extend(r,z),z,p,a,b,t,s};
                }
            }
        };
        visit(0,-1,-1);
        for(int t=0;t<int(E.size());t++){
            auto [i,j]=E[t];r[i]^=bit(j);visit(1,t,-1);
            for(int s=t+1;s<int(E.size());s++){
                auto [h,k]=E[s];r[h]^=bit(k);visit(2,t,s);r[h]^=bit(k);
            }
            r[i]^=bit(j);
        }
        for(int d=0;d<=2;d++)seedBoth[group][d]+=foundBoth[d];
    }
    for(int k=0;k<2;k++){
        cout<<(k?"score-3 centre":"140 distinct original centres; overlaps counted per centre")<<endl;
        for(int d=0;d<=2;d++){
            auto &c=ct[k][d];
            cout<<"distance "<<d<<" tested "<<c.tested
                <<" avoiding by single-end feasibility [neither,x-only,y-only,both]";
            for(auto v:c.cls)cout<<" "<<v;
            cout<<"; min joint / frequency "<<c.best<<" / "<<c.bestcount
                <<"; centres reaching both "<<seedBoth[k][d];
            if(c.both!=INF)cout<<"; min cross-only / frequency "<<c.both<<" / "<<c.bothcount;
            cout<<endl;
        }
        verify("best unrestricted",record[k][0]);
        verify("best jointly tested after both one-end tests pass",record[k][1]);
    }
}
'''
with TemporaryDirectory() as d:
    p = Path(d)
    f = p / "radius2.cpp"
    f.write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if cc is None:
        print("No C++ compiler; radius-two census not executed.")
    else:
        exe = p / "radius2"
        subprocess.run([cc, "-std=c++17", "-O3", "-march=native", str(f), "-o", str(exe)],
                       check=True, timeout=30)
        subprocess.run([str(exe)], check=True, timeout=250)
```
