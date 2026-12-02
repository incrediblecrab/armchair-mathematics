```python
from pathlib import Path
import shutil, subprocess

w = Path("/tmp/sector-ring-gi163zcj")
assert (w/"16.rot").exists() and (w/"sector.cpp").exists()
src = r'''
#define main previous_main
#include "sector.cpp"
#undef main
#include <random>
#include <tuple>
using namespace std;

struct Port {
    int t,d,idx,sgn;
    array<int,8> L{},R{};
};
struct Disk {
    Sphere g;
    array<unsigned,K> N{};
    bool read(ifstream &f,int n){
        g.n=n;
        if(!f.read((char*)g.d,n))return false;
        N.fill(0);
        for(int v=0;v<n;++v){
            f.read((char*)g.r[v],g.d[v]);assert(f);
            for(int j=0;j<g.d[v];++j)N[v]|=1u<<g.r[v][j];
        }
        return true;
    }
    template<class Fn> void ports(Fn fn)const{
        for(int d=0;d<g.n;++d){
            int k=g.d[d];
            for(int i=0;i<k;++i)for(int s:{1,-1}){
                Port p{};p.d=d;p.idx=i;p.sgn=s;
                p.L[0]=p.R[0]=g.r[d][i];unsigned L=0,R=0;
                for(int t=1;2*t<k;++t){
                    int a=g.r[d][(i+t*s+k)%k],b=g.r[d][(i-t*s+k)%k];
                    if((N[a]&L)||(N[b]&R))break;
                    L|=1u<<p.L[t-1];R|=1u<<p.R[t-1];
                    p.t=t;p.L[t]=a;p.R[t]=b;
                    if(t>=3)fn(p);
                }
            }
        }
    }
};
struct Pattern {
    string word;
    int side; // bit j-1: the RIGHT port, rather than LEFT, supplies position j
};
struct Trial : Search {
    bool check(const Disk &D,const Port &p,const Pattern &pat,int delta){
        int n=D.g.n;
        auto put=[&](int v,int c){cls[c]|=1u<<v;};
        put(p.L[0],0);
        unsigned skip=(1u<<p.d)|(1u<<p.L[0]);
        for(int j=1;j<=p.t;++j){
            int c=pat.word[j]-'0';
            put(p.L[j],c);put(p.R[j],c?1+(c-1+delta)%3:0);
            skip|=1u<<((pat.side&(1<<(j-1)))?p.L[j]:p.R[j]);
        }
        unsigned vertices=(1u<<n)-1;
        unsigned free=vertices&~((1u<<p.d)|cls[0]|cls[1]|cls[2]|cls[3]);
        unsigned req=vertices&~skip;
        unsigned large[K];int nl=0;
        for(unsigned vs=req;vs;vs&=vs-1){
            unsigned S=D.N[low(vs)]&~(1u<<p.d);assert(pc(S)>=3);
            int pinned=pc(seen(S));
            if(pinned+pc(free&S)<3)return false;
            if(pinned>=3)continue;
            if(pc(S)==3){
                for(int c=0;c<4;++c)if(pc(cls[c]&S)>1)return false;
                for(unsigned q=S;q;q&=q-1)pairmask[low(q)]|=S&~(1u<<low(q));
            }else large[nl++]=S;
        }
        unsigned assigned=~free;
        for(unsigned rem=free;rem;){
            int best=-1,score=-1;
            for(unsigned q=rem;q;q&=q-1){
                int v=low(q),z=3*pc(pairmask[v]&assigned)+pc(pairmask[v]);
                if(z>score){best=v;score=z;}
            }
            ord[k++]=best;rem^=1u<<best;assigned|=1u<<best;
        }
        for(int j=0;j<nl;++j){
            int i=k-1;while(i>=0 && !(large[j]&(1u<<ord[i])))--i;
            assert(i>=0);int v=ord[i];end[v][ne[v]++]=large[j];
        }
        if(!rec(0))return false;
        int C[K];for(int v=0;v<n;++v){
            unsigned z=seen(1u<<v);assert(pc(z)==int(v!=p.d));C[v]=z?low(z):-1;
        }
        assert(C[p.L[0]]==0);
        for(int j=1;j<=p.t;++j){
            int c=pat.word[j]-'0';
            assert(C[p.L[j]]==c && C[p.R[j]]==(c?1+(c-1+delta)%3:0));
        }
        for(int v=0;v<n;++v)if(v!=p.d){
            unsigned mask=0;
            for(int j=0;j<D.g.d[v];++j){
                int u=D.g.r[v][j];if(u!=p.d)mask|=1u<<C[u];
            }
            if(req&(1u<<v))assert(pc(mask)>=3);
            if(v==p.L[0])assert((mask&((1u<<1)|(1u<<(1+delta))))==
                                       ((1u<<1)|(1u<<(1+delta))));
        }
        return true;
    }
};
bool works(const Disk &D,const Port &p,const Pattern &pat){
    Trial a;if(!a.check(D,p,pat,1))return false;
    // If W only uses 0 and 1, swapping colors 2 and 3 gives the other sign.
    if(pat.word.find_first_of("23")==string::npos)return true;
    Trial b;return b.check(D,p,pat,2);
}
int main(){
    using Item=pair<Disk,Port>;
    vector<Item> sample[8];mt19937 rng(1404);
    for(int n=6;n<=16;++n){
        ifstream f(file(n),ios::binary);assert(f);Disk D;
        vector<Item> reservoir[8];int count[8]{};
        while(D.read(f,n))D.ports([&](const Port &p){
            int t=p.t, num=++count[t];
            if(num<=48)reservoir[t].push_back({D,p});
            else{
                int j=uniform_int_distribution<int>(0,num-1)(rng);
                if(j<48)reservoir[t][j]={D,p};
            }
        });
        for(int t=3;t<=6;++t)sample[t].insert(sample[t].end(),
                                    reservoir[t].begin(),reservoir[t].end());
    }
    Pattern pick[8]; 
    for(int t=3;t<=6;++t){
        vector<Pattern> choices;
        for(int q=0;q<1<<(2*(t-1));++q){
            string word="01";int x=q;
            for(int j=2;j<=t;++j){word+=char('0'+(x&3));x>>=2;}
            bool bad=false;unsigned used=0;
            for(int j=0;j<=t;++j){
                if(j>=2 && word[j]==word[j-2])bad=true;
                if(word[j]=='3' && !(used&4))bad=true;
                used|=1u<<(word[j]-'0');
            }
            if(bad)continue;
            for(int side=0;side<(1<<(t-1));++side)choices.push_back({word,side});
        }
        auto rank=[](const Pattern &a){
            unsigned colors=0;for(char c:a.word)colors|=1u<<(c-'0');
            return make_tuple(pc(a.side),pc(colors),a.word,a.side);
        };
        sort(choices.begin(),choices.end(),[&](auto &a,auto &b){return rank(a)<rank(b);});
        int tested=0;
        for(const auto &pat:choices){
            ++tested;bool ok=true;
            for(const auto &item:sample[t])if(!works(item.first,item.second,pat)){
                ok=false;break;
            }
            if(ok){pick[t]=pat;break;}
        }
        cout<<"port_edges "<<t<<" sample "<<sample[t].size()<<" patterns_tried "<<tested
            <<" chosen "<<(pick[t].word.empty()?"NONE":pick[t].word);
        if(!pick[t].word.empty())cout<<" right_responsibility_bits "<<pick[t].side;
        cout<<endl;
    }
    long long sums[8]{},failed[8]{};
    for(int n=6;n<=16;++n){
        ifstream f(file(n),ios::binary);Disk D;int idx=0;
        long long cnt[8]{},bad[8]{};
        while(D.read(f,n)){
            D.ports([&](const Port &p){
                int t=p.t;++cnt[t];if(pick[t].word.empty())return;
                if(!works(D,p,pick[t])){
                    if(!(bad[t]++))cout<<"first missing pattern at "<<n<<" sphere "<<idx
                          <<" del "<<p.d<<" rim_index "<<p.idx<<" sign "<<p.sgn
                          <<" port_edges "<<t<<endl;
                }
            });++idx;
        }
        cout<<"order "<<n<<" oriented sectors:";
        for(int t=3;t<=6;++t){
            cout<<" "<<cnt[t];sums[t]+=cnt[t];failed[t]+=bad[t];
        }
        cout<<" failed chosen pattern:";
        for(int t=3;t<=6;++t)cout<<" "<<(pick[t].word.empty()?-1:bad[t]);
        cout<<endl;
    }
    for(int t=3;t<=6;++t)cout<<"sum "<<t<<" "<<sums[t]<<" missing "
                                <<(pick[t].word.empty()?-1:failed[t])<<endl;
}
'''
(w/"long.cpp").write_text(src)
cc=shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-std=c++17","-O3","long.cpp","-o","long"],cwd=w,check=True)
subprocess.run(["./long"],cwd=w,check=True,timeout=265)
```
