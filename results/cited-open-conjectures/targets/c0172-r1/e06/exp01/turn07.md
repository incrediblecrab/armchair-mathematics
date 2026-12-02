```python
# A seam may choose between two words/obligation splits. Compute the
# Boolean transition relations and test their products, not just common loops.
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using B=uint8_t;using M=uint64_t;
constexpr int K=16;
U bit(int i){return 1u<<i;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
struct G{
    int n=0;B d[K]{},r[K][K]{};U N[K]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void ins(int v,int i,int a){
        for(int j=d[v];j>i;--j)r[v][j]=r[v][j-1];r[v][i]=a;++d[v];
    }
    void finish(){
        int sum=0;
        for(int v=0;v<n;++v){
            N[v]=0;sum+=d[v];assert(d[v]>=4);
            for(int j=0;j<d[v];++j){
                int a=r[v][j],b=r[v][(j+1)%d[v]];
                assert(a<n && a!=v && !(N[v]&bit(a)));N[v]|=bit(a);
                assert(r[a][(pos(a,b)+1)%d[a]]==v);
            }
        }assert(sum==6*n-12);
    }
    G split(int v,int i,int j)const{
        G b=*this;int w=b.n++,a=r[v][i],c=r[v][j];b.d[v]=0;
        for(int z=0;z<=i;++z)b.add(v,r[v][z]);b.add(v,w);
        for(int z=j;z<d[v];++z)b.add(v,r[v][z]);
        for(int z=i;z<=j;++z)b.add(w,r[v][z]);b.add(w,v);
        b.ins(a,pos(a,v),w);b.ins(c,pos(c,v)+1,w);
        for(int z=i+1;z<j;++z){int u=r[v][z];b.r[u][pos(u,v)]=w;}return b;
    }
    string rooted(int v,int j,int s)const{
        B ord[K]{},par[K]{},ix[K];fill(ix,ix+n,255);
        ord[0]=v;par[v]=r[v][j];ix[v]=0;int m=1;
        string out;out.reserve(7*n);
        for(int k=0;k<m;++k){
            int u=ord[k],i=pos(u,par[u]);out+=char(d[u]);
            for(int z=0;z<d[u];++z){
                int a=r[u][i];if(ix[a]==255){ix[a]=m;ord[m++]=a;par[a]=u;}
                out+=char(ix[a]);i+=s;if(i<0)i+=d[u];if(i==d[u])i=0;
            }
        }assert(m==n);return out;
    }
    string canon()const{
        int md=*min_element(d,d+n);assert(md<=5);M best=~M(0);string ans;
        for(int v=0;v<n;++v)if(d[v]==md)
            for(int j=0;j<md;++j)for(int s:{1,-1}){
                M w=0;int i=j;
                for(int k=0;k<md;++k){
                    w=w*32+d[r[v][i]];i+=s;if(i<0)i+=md;if(i==md)i=0;
                }if(w>best)continue;
                string t=rooted(v,j,s);
                if(w<best || ans.empty() || t<ans){best=w;ans=move(t);}
            }return ans;
    }
};
struct Port{uint16_t id;B d,l[6],r[6];};
vector<G> lib;
vector<Port> data_[6];
void generate(){
    G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int u:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,u);
    }
    vector<G> lev={o};
    for(int n=6;n<=16;++n){
        unordered_set<string> keys;vector<G> next;
        for(auto &g:lev){
            g.finish();int id=lib.size();lib.push_back(g);
            for(int d=0;d<n;++d){
                int k=g.d[d];if(k<7)continue;
                for(int i=0;i<k;++i)for(int s:{1,-1}){
                    Port p{};p.id=id;p.d=d;p.l[0]=p.r[0]=g.r[d][i];U L=0,R=0;
                    for(int t=1;2*t<k && t<=5;++t){
                        int a=g.r[d][(i+t*s+k)%k],b=g.r[d][(i-t*s+k)%k];
                        if((g.N[a]&L)||(g.N[b]&R))break;
                        L|=bit(p.l[t-1]);R|=bit(p.r[t-1]);
                        p.l[t]=a;p.r[t]=b;if(t>=3)data_[t].push_back(p);
                    }
                }
            }
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)next.push_back(b);
                }
        }lev.swap(next);
    }
    assert(lib.size()==38970 && data_[3].size()==1546782 &&
           data_[4].size()==261712 && data_[5].size()==15058);
}
const int P[2][4]={{0,2,1,3},{0,2,3,1}};
int img[2][16];
struct Mode{
    string w;int side;vector<pair<int,int>> Q;
    Mode(string word,int z):w(word),side(z){
        for(int j=1;j<(int)w.size();++j){
            U base=bit(w[j-1]-'0');
            if(j+1<(int)w.size())base|=bit(w[j+1]-'0');
            for(int q=0;q<16;++q)if(pc(q)==2 && (base&q)==base)Q.emplace_back(j,q);
        }
    }
};
struct Search{
    M sat[K][4]{},due[K]{};
    int C[K],ord[K],k=0;
    bool dfs(int i,M need){
        if(!need){for(;i<k;++i)C[ord[i]]=0;return true;}
        if(i==k)return false;
        int v=ord[i];
        for(int j=0;j<4;++j){
            int c=(v+j+i)&3;M rest=need&~sat[v][c];
            if(!(rest&due[i]) && dfs(i+1,rest)){C[v]=c;return true;}
        }return false;
    }
    bool run(const Port &p,const Mode &A,const Mode &B_,int step,bool pinsOnly=false){
        const auto &g=lib[p.id];int t=A.w.size()-1,nc=0;
        U cls[4]{},S[64];int forbidden[64];
        auto put=[&](int v,int c){cls[c]|=bit(v);C[v]=c;};
        put(p.l[0],0);
        for(int j=1;j<=t;++j){put(p.l[j],A.w[j]-'0');put(p.r[j],P[step][B_.w[j]-'0']);}
        U free=(bit(g.n)-1)&~(bit(p.d)|cls[0]|cls[1]|cls[2]|cls[3]);
        auto escape=[&](int v,int q){
            U ns=g.N[v]&~bit(p.d);
            for(int c=0;c<4;++c)if(!(q&bit(c)) && (ns&cls[c]))return true;
            if(!(ns&free))return false;
            assert(nc<63);S[nc]=ns&free;forbidden[nc++]=q;return true;
        };
        if(!pinsOnly){
            for(int i=0;i<(int)A.Q.size();++i)if(A.side&bit(i)){
                auto [j,q]=A.Q[i];if(!escape(p.l[j],q))return false;
            }
            for(int i=0;i<(int)B_.Q.size();++i)if(!(B_.side&bit(i))){
                auto [j,q]=B_.Q[i];if(!escape(p.r[j],img[step][q]))return false;
            }
        }
        for(U vs=free;vs;vs&=vs-1)for(int q:{3,5,6,9,10,12})
            if(!escape(lo(vs),q))return false;
        int score[K]{};
        for(int z=0;z<nc;++z)for(U vs=S[z];vs;vs&=vs-1){
            int v=lo(vs);score[v]+=24/pc(S[z]);
            for(int c=0;c<4;++c)if(!(forbidden[z]&bit(c)))sat[v][c]|=M(1)<<z;
        }
        for(U vs=free;vs;vs&=vs-1)ord[k++]=lo(vs);
        sort(ord,ord+k,[&](int x,int y){return score[x]>score[y];});
        M used=0;for(int i=k-1;i>=0;--i){
            M here=0;for(int c=0;c<4;++c)here|=sat[ord[i]][c];
            due[i]=here&~used;used|=here;
        }
        assert(used==(M(1)<<nc)-1);if(!dfs(0,used))return false;
        U nb[K]{};
        for(int v=0;v<g.n;++v)if(v!=p.d){
            for(int j=0;j<g.d[v];++j){int u=g.r[v][j];if(u!=p.d)nb[v]|=bit(C[u]);}
            if(free&bit(v))assert(pc(nb[v])>=3);
        }
        assert(C[p.l[0]]==0 && (nb[p.l[0]]&6)==6);
        for(int j=1;j<=t;++j)assert(C[p.l[j]]==A.w[j]-'0' && C[p.r[j]]==P[step][B_.w[j]-'0']);
        if(!pinsOnly){
            for(int i=0;i<(int)A.Q.size();++i)if(A.side&bit(i)){
                auto [j,q]=A.Q[i];assert(nb[p.l[j]]&~U(q));
            }
            for(int i=0;i<(int)B_.Q.size();++i)if(!(B_.side&bit(i))){
                auto [j,q]=B_.Q[i];assert(nb[p.r[j]]&~U(img[step][q]));
            }
        }return true;
    }
};
int mul[16][16];signed char memo[65536]{};
bool allcycles(int family){
    if(memo[family])return memo[family]>0;
    int reach=family;
    for(;;){
        int next=reach;
        for(U i=reach;i;i&=i-1)for(U j=family;j;j&=j-1)
            next|=bit(mul[lo(i)][lo(j)]);
        if(next==reach)break;reach=next;
    }
    // A loopless relation on two states has a loopless cube. Thus this
    // also exactly tests the stronger requirement for all lengths >=3.
    bool ok=true;for(U i=reach;i;i&=i-1)if(!(lo(i)&9))ok=false;
    memo[family]=ok?1:-1;return ok;
}
void test(int t){
    auto &D=data_[t];Mode A(t==3?"0122":t==4?"01201":"011001",t==4?5:1);
    vector<B> aa(2*D.size());vector<int> hard,panel;
    int holes[2]{},pins[2]{};
    mt19937 rng(140407+t);
    for(int i=0;i<(int)aa.size();++i){
        Search s;int g=i&1;aa[i]=s.run(D[i/2],A,A,g);
        if(!aa[i]){
            hard.push_back(i);++holes[g];Search z;
            pins[g]+=!z.run(D[i/2],A,A,g,true);
        }
    }
    cout<<"t="<<t<<" absent AA by label step "<<holes[0]<<","<<holes[1]
        <<"; absent even with only off-port demands "<<pins[0]<<","<<pins[1]<<endl;
    shuffle(hard.begin(),hard.end(),rng);panel=hard;
    for(int n=6;n<=16;++n){
        vector<int> s;int count=0;
        for(int i=0;i<(int)aa.size();++i)if(lib[D[i/2].id].n==n){
            if(++count<=40)s.push_back(i);
            else{int h=uniform_int_distribution<int>(0,count-1)(rng);if(h<40)s[h]=i;}
        }panel.insert(panel.end(),s.begin(),s.end());
    }
    vector<Mode> opt;
    for(int z=0;z<1<<(2*(t-1));++z){
        string w="01";int x=z;
        for(int j=2;j<=t;++j){w+=char('0'+(x&3));x>>=2;}
        bool bad=false;for(int j=2;j<=t;++j)if(w[j]==w[j-2])bad=true;
        if(bad || w.back()=='0')continue;
        Mode q(w,0);
        for(int side=0;side<1<<(int)q.Q.size();++side)if(w!=A.w || side!=A.side){
            q.side=side;opt.push_back(q);
        }
    }
    auto rank=[&](const Mode &q){
        int m=q.Q.size();
        return make_tuple(q.w!=A.w,min(pc(q.side),m-pc(q.side)),q.w,q.side);
    };
    sort(opt.begin(),opt.end(),[&](const Mode &a,const Mode &b){return rank(a)<rank(b);});
    int tried=0,single=0,panels=0;auto start=chrono::steady_clock::now();
    for(const Mode &b:opt){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>66)break;
        ++tried;bool ok=true;
        for(int i:hard){Search s;if(!s.run(D[i/2],b,b,i&1)){ok=false;break;}}
        if(!ok)continue;++single;
        auto relation=[&](int i){
            const auto &p=D[i/2];int g=i&1;
            Search s,u,v;
            return int(aa[i]) | (s.run(p,A,b,g)<<1) | (u.run(p,b,A,g)<<2)
                 | (v.run(p,b,b,g)<<3);
        };
        int fam=0;int repr[16];fill(repr,repr+16,-1);
        for(int i:panel){
            int r=relation(i);repr[r]=i;fam|=bit(r);
            if(!allcycles(fam)){ok=false;break;}
        }
        if(!ok)continue;++panels;
        for(int i=0;i<(int)aa.size();++i){
            int r=relation(i);if(fam&bit(r))continue;
            fam|=bit(r);repr[r]=i;
            if(!allcycles(fam)){
                for(int k:repr)if(k>=0)panel.insert(panel.begin(),k);
                ok=false;break;
            }
        }
        if(ok){
            cout<<"TWO-MODE CERTIFICATE t="<<t<<" sectors="<<D.size()
                <<" mode A="<<A.w<<"/"<<A.side<<" mode B="<<b.w<<"/"<<b.side
                <<" matrices:";
            for(int j=0;j<16;++j)if(fam&bit(j))cout<<" "<<j;
            cout<<" tested alternatives "<<tried<<endl;return;
        }
    }
    cout<<"no two-mode certificate from "<<tried<<"/"<<opt.size()
        <<" alternatives; passing necessary single-type test "<<single
        <<"; passing adversarial panel "<<panels<<endl;
}
int main(){
    for(int p=0;p<2;++p)for(int q=0;q<16;++q)for(int c=0;c<4;++c)
        if(q&bit(c))img[p][q]|=bit(P[p][c]);
    for(int x=0;x<16;++x)for(int y=0;y<16;++y)
        for(int i=0;i<2;++i)for(int j=0;j<2;++j)for(int k=0;k<2;++k)
            if((x&bit(2*i+k)) && (y&bit(2*k+j)))mul[x][y]|=bit(2*i+j);
    generate();for(int t:{3,4,5})test(t);
}
'''
with tempfile.TemporaryDirectory(prefix="twomode-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","run.cpp","-o","run"],
                   cwd=p,check=True)
    subprocess.run(["./run"],cwd=p,check=True,timeout=275)
```
