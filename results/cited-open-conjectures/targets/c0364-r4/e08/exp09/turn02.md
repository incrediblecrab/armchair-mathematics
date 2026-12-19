```python
from pathlib import Path
import shutil
import subprocess

w = Path("/home/runner/work/_temp/w/ktt_join8_m6nwv6c3")
assert (w / "cat.0").stat().st_size == 439244 * 59
(w / "sieve.cpp").write_text(r'''
#include "lr.hpp"
#include <chrono>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <tuple>
using U=std::array<signed char,21>;
using B=std::uint64_t;
struct T { B a,b; };
struct Rec {unsigned id;T mask;};
struct Move {U v;T neg;int n,weight;};
struct LUT {B a[11][256]{};};
inline B blocked(const LUT& f,B a,B b){
    return f.a[0][(unsigned char)a]|f.a[1][(unsigned char)(a>>8)]|
        f.a[2][(unsigned char)(a>>16)]|f.a[3][(unsigned char)(a>>24)]|
        f.a[4][(unsigned char)(a>>32)]|f.a[5][(unsigned char)(a>>40)]|
        f.a[6][(unsigned char)(a>>48)]|f.a[7][(unsigned char)(a>>56)]|
        f.a[8][(unsigned char)b]|f.a[9][(unsigned char)(b>>8)]|
        f.a[10][(unsigned char)(b>>16)];
}
U flip(U v){for(auto& x:v)x=-x;return v;}
int main(int argc,char** argv){
    int startgroup=argc>1?std::atoi(argv[1]):0;
    std::ifstream in("cat.0",std::ios::binary);
    std::map<U,std::vector<Rec>> g;
    unsigned char raw[59];unsigned nr=0;
    while(in.read((char*)raw,59)){
        U u;for(int j=0;j<21;j++)u[j]=int(raw[27+j])-int(raw[6+j]);
        T t{};std::memcpy(&t.a,raw+48,8);std::memcpy(&t.b,raw+56,3);
        g[u].push_back({nr++,t});
    }
    assert(nr==439244);
    std::set<U> dirs;
    for(auto& p:g){dirs.insert(p.first);dirs.insert(flip(p.first));}
    for(int i=0;i<21;i++)for(int j=i;j<21;j++){
        U u{};u[i]=u[j]=1;dirs.insert(u);dirs.insert(flip(u));
    }
    auto D=rhombi();std::vector<Move> moves;
    for(U v:dirs){
        H h{};int k=0,wt=0;
        for(int j=2;j<=7;j++)for(int i=1;i<j;i++){
            int z=v[k++];wt+=std::abs(z);h[ix(i,j)]=z;
        }
        T neg{};int negs=0;bool ok=true;
        for(int q=0;q<84;q++){
            int z=slack(h,D[q]);
            if(z < -1){ok=false;break;}
            if(z<0){(q<64?neg.a:neg.b)|=B(1)<<(q%64);negs++;}
        }
        if(ok)moves.push_back({v,neg,negs,wt});
    }
    std::sort(moves.begin(),moves.end(),[](auto& x,auto& y){
        return std::make_tuple(x.weight!=1,x.n,x.weight,x.v)
             < std::make_tuple(y.weight!=1,y.n,y.weight,y.v);
    });
    if(moves.size()>768)moves.resize(768);
    int nb=(moves.size()+63)/64;std::vector<LUT> f(nb);
    for(int k=0;k<(int)moves.size();k++){
        auto t=moves[k].neg;
        for(int j=0;j<11;j++){
            unsigned char z=j<8?t.a>>(8*j):t.b>>(8*(j-8));
            for(int byte=1;byte<256;byte++)if(z&byte)
                f[k/64].a[j][byte]|=B(1)<<(k%64);
        }
    }
    std::ofstream groups("groups",std::ios::binary);
    for(auto& [u,rs]:g){
        unsigned n=rs.size();groups.write((char*)&n,4);
        for(auto r:rs)groups.write((char*)&r.id,4);
    }
    groups.close();
    std::ofstream out("live."+std::to_string(startgroup),std::ios::binary);
    auto start=std::chrono::steady_clock::now();
    B all=0,oned=0,four=0,live=0;int gi=0;
    std::vector<B> hist(nb);
    for(auto& [u,rs]:g){
        if(gi<startgroup){gi++;continue;}
        std::vector<B> eligible(nb,0);
        for(int k=0;k<(int)moves.size();k++)
            if(moves[k].v!=u && moves[k].v!=flip(u))
                eligible[k/64]|=B(1)<<(k%64);
        int n=(int)rs.size();B pairs=B(n)*(n-1)/2;
        std::vector<B> bits((pairs+63)/64);
        B pos=0;
        for(int i=0;i<n;i++){
            T x=rs[i].mask;
            for(int j=i+1;j<n;j++,pos++){
                T y=rs[j].mask;
                B a=x.a&y.a,b=x.b&y.b;
                // The cone is exactly the known summand tangent line in this case.
                if((a==x.a && b==x.b)||(a==y.a && b==y.b)){oned++;continue;}
                // Every non-tight midpoint slack at W is an integer >=1.
                // Thus an unblocked move with Dv >= -1 gives a fourth base hive.
                int k=0;while(k<nb && !(eligible[k]&~blocked(f[k],a,b)))k++;
                if(k<nb){four++;hist[k]++;continue;}
                bits[pos/64]|=B(1)<<(pos%64);live++;
            }
        }
        assert(pos==pairs);all+=pairs;
        out.write((char*)bits.data(),bits.size()*8);
        gi++;
        if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>208)break;
    }
    out.close();assert(out && all==oned+four+live);
    std::cout<<"group interval ["<<startgroup<<","<<gi<<")/"<<g.size()
             <<"; tested "<<all<<"; tangent line "<<oned
             <<"; explicit fourth base hive "<<four<<"; unresolved "<<live
             <<"\nmove batches:";
    for(auto x:hist)std::cout<<" "<<x;std::cout<<"\n";
}
''')
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc, "-O3", "-std=c++17", "sieve.cpp", "-o", "sieve"], cwd=w, check=True)
subprocess.run([str(w/"sieve")], cwd=w, check=True)
```
