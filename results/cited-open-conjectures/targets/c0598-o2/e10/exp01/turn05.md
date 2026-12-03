```python
from pathlib import Path
import tempfile, subprocess

work = Path(tempfile.mkdtemp(prefix="p6-reply-stars-"))
src = work / "stars.cpp"
src.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using G=array<int,10>;
int pc(int m){return __builtin_popcount((unsigned)m);}
int lo(int m){return __builtin_ctz((unsigned)m);}
void edge(G&g,int a,int b){g[a]|=1<<b;g[b]|=1<<a;}
bool path(const G&g,int u,int allowed,int left){
    int nb=g[u]&allowed;
    if(left==1)return nb;
    for(int z=nb;z;z&=z-1)if(path(g,lo(z),allowed&~g[u],left-1))return true;
    return false;
}
bool p6(const G&g,int n){
    for(int u=0;u<n;++u)if(path(g,u,((1<<n)-1)^(1<<u),5))return true;
    return false;
}
int main(int argc,char**argv){
    ofstream out(argv[1]);
    // 0=v,1=x,2=i,3=r, then B, J=X intersect N(r),
    // Y=N(v) intersect N(r), U=N_Q(r). This is ALL of N_G(r).
    // For every B vertex, the shift (v,x,i)->(x,i,a) requires a Y
    // vertex missing x,i,a. The move to (v,i,a) instead requires J.
    map<array<int,4>,array<long long,5>> hist;
    for(int b=2;b<=4;++b)for(int j=1;j<=4;++j)
    for(int y=1;y<=4;++y)for(int u=0;u<=2;++u){
        int n=4+b+j+y+u;if(n>10)continue;
        int B=((1<<b)-1)<<4,J=((1<<j)-1)<<(4+b);
        int Y=((1<<y)-1)<<(4+b+j),U=((1<<u)-1)<<(4+b+j+y);
        int H=(1<<2)|(1<<3)|B|J|U, nr=(1<<3)|B|J|Y|U;
        G base{};edge(base,0,1);edge(base,1,2);
        for(int z=B|J|Y|U;z;z&=z-1)edge(base,3,lo(z));
        for(int z=B;z;z&=z-1)edge(base,2,lo(z));
        for(int z=J;z;z&=z-1)edge(base,1,lo(z));
        for(int z=Y;z;z&=z-1)edge(base,0,lo(z));
        // Complete-to-Q property.
        for(int z=B;z;z&=z-1)for(int w=U;w;w&=w-1)edge(base,lo(z),lo(w));
        vector<pair<int,int>> opt;
        auto allow=[&](int a,int c){opt.push_back({a,c});};
        for(int z=Y;z;z&=z-1)allow(1,lo(z));
        for(int z=Y|J;z;z&=z-1)allow(2,lo(z));
        for(int a=4;a<n;++a)for(int c=a+1;c<n;++c)if(!(base[a]>>c&1))allow(a,c);
        // Quotient by permutations within each of the four distinguished sets.
        vector<int> per(n);for(int a=0;a<n;++a)per[a]=a;
        vector<vector<int>> maps;
        do{
            if(per[0]!=0||per[1]!=1||per[2]!=2||per[3]!=3)break;
            bool ok=true;for(int z:{B,J,Y,U})for(int w=z;w;w&=w-1)
                if(!(z>>per[lo(w)]&1))ok=false;
            if(!ok)continue;
            vector<int> f;
            for(auto [a,c]:opt){
                int s=per[a],t=per[c];if(s>t)swap(s,t);
                auto it=find(opt.begin(),opt.end(),make_pair(s,t));
                assert(it!=opt.end());f.push_back(it-opt.begin());
            }
            maps.push_back(f);
        }while(next_permutation(per.begin(),per.end()));
        vector<bool> seen(1u<<opt.size());
        auto&h=hist[{b,j,y,u}];
        for(unsigned m=0;m<seen.size();++m){
            if(seen[m])continue;
            for(auto&f:maps){int k=0;for(int z=m;z;z&=z-1)k|=1<<f[lo(z)];seen[k]=true;}
            G g=base;
            for(int z=m;z;z&=z-1){auto [a,c]=opt[lo(z)];edge(g,a,c);}
            bool ok=true;for(int a=0;a<n;++a)if(pc(g[a])>6)ok=false;
            if(!ok)continue;
            for(int a=B;a;a&=a-1){
                int A=g[lo(a)]|(a&-a);
                if(!(B&~A)||!(J&~A&~g[2])||!(Y&~A&~g[2]&~g[1]))ok=false;
            }
            if(!ok)continue;
            ++h[0];
            if(p6(g,n))continue;
            ++h[1];
            G P=g;for(int a=0;a<n;++a)P[a]|=1<<a;
            for(int z=P[0];z&&ok;z&=z-1)
            for(int w=P[1];w&&ok;w&=w-1)
            for(int s=P[2];s&&ok;s&=s-1)
                if(!(nr&~(P[lo(z)]|P[lo(w)]|P[lo(s)])))ok=false;
            if(!ok)continue;
            ++h[2];
            for(int a=0;a<n;++a)if(a!=3&&!(g[3]&~P[a]))ok=false;
            if(!ok)continue;
            ++h[3];
            bool corefold=false;
            for(int w=H^(1<<3);w;w&=w-1)if(!(g[3]&H&~P[lo(w)]))corefold=true;
            h[4]+=!corefold;
            out<<b<<" "<<j<<" "<<y<<" "<<u<<" "<<!corefold;
            for(int a=0;a<n;++a)out<<" "<<g[a];out<<"\n";
        }
    }
    cout<<"b j y u : three named replies, P6-free, all local simultaneous moves, no global r-fold, no core r-fold\n";
    for(auto&[key,h]:hist){for(int z:key)cout<<z<<" ";cout<<":";
        for(auto z:h)cout<<" "<<z;cout<<"\n";}
}
''')
exe = work / "stars"
subprocess.run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
print(subprocess.run([str(exe),str(work/"stars.txt")],check=True,text=True,
                     capture_output=True,timeout=230).stdout)
print("saved",work)
```
