```python
from pathlib import Path
import subprocess

# Rebuild the profiles from the rooted polygon grammar. At endpoint colors
# (0,b), each endpoint sees the other; deleting that known bit from its
# four-bit mask leaves an index 0..7. Thus one uint64 stores all joint pairs.
src = r'''
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
#include <algorithm>
using namespace std;
using U=uint64_t;
struct Sig {
    array<U,2> p;
    bool bare;
    bool operator<(const Sig& v)const {
        return p!=v.p ? p<v.p : bare<v.bare;
    }
};
int compress(int m,int b){return (m&((1<<b)-1))|((m>>(b+1))<<b);}
int expand(int i,int b){return (i&((1<<b)-1))|((i>>b)<<(b+1))|(1<<b);}
int relabel(int m,const array<int,4>& f){
    int q=0; for(int i=0;i<4;i++)if(m>>i&1)q|=1<<f[i];return q;
}
template<class F> void visit(const Sig&s,int a,int b,F fun){
    int k=(a!=b);
    array<int,4> f={a,-1,-1,-1}; int n=1;
    if(k)f[n++]=b;
    for(int c=0;c<4;c++)if(c!=a&&c!=b)f[n++]=c;
    for(U v=s.p[k];v;v&=v-1){
        int i=__builtin_ctzll(v);
        fun(relabel(expand(i/8,k),f),relabel(expand(i%8,0),f));
    }
}
struct Term {int b,t,z;};
vector<Term> terms;
struct Tables {array<uint16_t,8> L{},R{};};
struct Profile {Sig s;vector<Tables> tab;};
vector<Profile> db;
map<Sig,int> ids;
int add(Sig s){
    auto [it,newp]=ids.emplace(s,db.size());
    if(!newp)return it->second;
    assert(db.size()<3000);
    Profile d{s,{}};
    for(auto [b,t,z]:terms){
        Tables h; int center=z<0?0:1<<z;
        visit(s,0,t,[&](int at_a,int at_t){
            int i=compress(at_a|(1<<b)|center,b);
            for(int q=0;q<16;q++)
                if(__builtin_popcount(at_t|q|center)>=3)h.L[i]|=1u<<q;
        });
        visit(s,t,b,[&](int at_t,int at_b){
            int i=compress(at_b|1|center,0);
            h.R[i]|=1u<<at_t;
        });
        d.tab.push_back(h);
    }
    db.push_back(d);return it->second;
}
Sig join(int l,int r,bool mark){
    Sig out{{0,0},false};
    for(size_t h=0;h<terms.size();h++){
        auto [b,t,z]=terms[h];
        if((z>=0)!=mark)continue;
        if(!mark && db[l].s.bare && db[r].s.bare){
            // The common child endpoint t has exactly two neighbors here.
            if(b)out.p[b]|=U(1)<<(8*compress((1<<b)|(1<<t),b)+compress(1|(1<<t),0));
            continue;
        }
        auto &L=db[l].tab[h].L,&R=db[r].tab[h].R;
        for(int i=0;i<8;i++)if(L[i])
            for(int j=0;j<8;j++)if(L[i]&R[j])out.p[b]|=U(1)<<(8*i+j);
    }
    return out;
}
int main(){
    for(int b:{0,1})for(int t=0;t<4;t++)for(int z=-1;z<4;z++)
        if(z<0 || (b && t!=0 && t!=b))terms.push_back({b,t,z});
    add({{1,1},true});
    for(int n=0;n<(int)db.size();n++)
        for(int j=0;j<=n;j++)for(int m=0;m<2;m++){
            add(join(n,j,m));
            if(n!=j)add(join(j,n,m));
        }
    long long demands=0,failed=0;
    int equal_possible=0,min_joint=100,max_joint=0;
    for(auto& d:db)if(!d.s.bare){
        equal_possible+=(d.s.p[0]!=0);
        for(int a=0;a<4;a++)for(int b=0;b<4;b++)if(a!=b)
            for(int t=0;t<4;t++)if(t!=a&&t!=b){
                int witnesses=0;
                visit(d.s,a,b,[&](int x,int y){witnesses+=((x&y)>>t)&1;});
                demands++;failed+=!witnesses;
                min_joint=min(min_joint,witnesses);max_joint=max(max_joint,witnesses);
            }
    }
    printf("profiles=%zu ordered_joins_including_mark_choice=%zu nonbare_allow_equal=%d\n",
           db.size(),2*db.size()*db.size(),equal_possible);
    printf("fixed_ordered_endpoint_and_normalized_tip_demands=%lld failures=%lld joint_pair_count_range=%d..%d\n",
           demands,failed,min_joint,max_joint);
}
'''
Path("profiles.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-std=c++17", "profiles.cpp", "-o", "profiles"], check=True)
subprocess.run(["./profiles"], check=True)
```
