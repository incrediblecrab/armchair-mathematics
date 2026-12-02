```python
# Stateless run: regenerate the sphere rotations and test longer ports in
# the same process. No files from previous runs are required.
import shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <random>
#include <string>
#include <tuple>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;
using B=uint8_t;
constexpr int K=16;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
U bit(int i){return 1u<<i;}
struct G {
    int n=0; B d[K]{},r[K][K]{};
    void add(int v,int a){r[v][d[v]++]=a;}
    int pos(int v,int a)const{for(int j=0;j<d[v];++j)if(r[v][j]==a)return j;abort();}
    void ins(int v,int j,int a){
        for(int k=d[v];k>j;--k)r[v][k]=r[v][k-1];
        r[v][j]=a;++d[v];
    }
    void check()const{
        int sum=0;
        for(int v=0;v<n;++v){
            assert(d[v]>=4);sum+=d[v];U used=bit(v);
            for(int j=0;j<d[v];++j){
                int a=r[v][j],b=r[v][(j+1)%d[v]];
                assert(a<n && !(used&bit(a)));used|=bit(a);
                assert(r[a][(pos(a,b)+1)%d[a]]==v);
            }
        }
        assert(sum==6*n-12);
    }
    G split(int v,int i,int j)const{
        G t=*this;int w=t.n++,a=r[v][i],b=r[v][j];
        t.d[v]=0;for(int z=0;z<=i;++z)t.add(v,r[v][z]);
        t.add(v,w);for(int z=j;z<d[v];++z)t.add(v,r[v][z]);
        for(int z=i;z<=j;++z)t.add(w,r[v][z]);
        t.add(w,v);t.ins(a,pos(a,v),w);t.ins(b,pos(b,v)+1,w);
        for(int z=i+1;z<j;++z){int u=r[v][z];t.r[u][pos(u,v)]=w;}
        return t;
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
        }
        assert(m==n);return out;
    }
    string canon()const{
        int md=*min_element(d,d+n);assert(md<=5);
        uint64_t best=~uint64_t(0);string ans;
        for(int v=0;v<n;++v)if(d[v]==md)
            for(int j=0;j<md;++j)for(int s:{1,-1}){
                uint64_t w=0;int i=j;
                for(int k=0;k<md;++k){
                    w=w*32+d[r[v][i]];i+=s;if(i<0)i+=md;if(i==md)i=0;
                }
                if(w>best)continue;
                string t=rooted(v,j,s);
                if(w<best || ans.empty() || t<ans){best=w;ans=move(t);}
            }
        return ans;
    }
};
struct Port{int t,d,i,s,l[8]{},r[8]{};};
using Adj=array<U,K>;
Adj adj(const G &g){
    Adj N{};for(int v=0;v<g.n;++v)for(int j=0;j<g.d[v];++j)N[v]|=bit(g.r[v][j]);
    return N;
}
template<class F> void ports(const G &g,const Adj &N,F fn){
    for(int d=0;d<g.n;++d){
        int k=g.d[d];assert(k<=14);
        if(k<7)continue;
        for(int i=0;i<k;++i)for(int s:{1,-1}){
            Port p{};p.d=d;p.i=i;p.s=s;p.l[0]=p.r[0]=g.r[d][i];U L=0,R=0;
            for(int t=1;2*t<k;++t){
                int a=g.r[d][(i+t*s+k)%k],b=g.r[d][(i-t*s+k)%k];
                if((N[a]&L)||(N[b]&R))break;
                L|=bit(p.l[t-1]);R|=bit(p.r[t-1]);
                p.t=t;p.l[t]=a;p.r[t]=b;if(t>=3)fn(p);
            }
        }
    }
}
struct Pat{string w;int side;};
struct Search{
    U cls[4]{},neq[K]{},end[K][K]{};
    int ne[K]{},order[K]{},k=0;
    U seen(U S)const{
        return (!!(S&cls[0])) | ((!!(S&cls[1]))<<1)
            | ((!!(S&cls[2]))<<2) | ((!!(S&cls[3]))<<3);
    }
    bool dfs(int i){
        if(i==k)return true;
        int v=order[i];U allow=15&~seen(neq[v]);
        for(int j=0;allow && j<ne[v];++j){
            U m=seen(end[v][j]);if(pc(m)<2)return false;
            if(pc(m)==2)allow&=~m;
        }
        for(int j=0;j<4;++j){
            int c=(v+j+i)&3;if(!(allow&bit(c)))continue;
            cls[c]|=bit(v);if(dfs(i+1))return true;cls[c]^=bit(v);
        }
        return false;
    }
    bool run(const G &g,const Adj &N,const Port &p,const Pat &pat,int delta){
        int h=p.l[0];U skip=bit(p.d)|bit(h);cls[0]=bit(h);
        for(int j=1;j<=p.t;++j){
            int c=pat.w[j]-'0',e=c?1+(c-1+delta)%3:0;
            cls[c]|=bit(p.l[j]);cls[e]|=bit(p.r[j]);
            skip|=bit(pat.side&bit(j-1)?p.l[j]:p.r[j]);
        }
        U V=bit(g.n)-1,free=V&~(bit(p.d)|cls[0]|cls[1]|cls[2]|cls[3]);
        U req=V&~skip,large[K];int nl=0;
        for(U vs=req;vs;vs&=vs-1){
            U S=N[lo(vs)]&~bit(p.d);assert(pc(S)>=3);
            int pinned=pc(seen(S));
            if(pinned+pc(free&S)<3)return false;
            if(pinned>=3)continue;
            if(pc(S)==3){
                for(int c=0;c<4;++c)if(pc(cls[c]&S)>1)return false;
                for(U q=S;q;q&=q-1)neq[lo(q)]|=S&~bit(lo(q));
            }else large[nl++]=S;
        }
        for(U rem=free;rem;){
            int best=-1,score=-1;
            for(U q=rem;q;q&=q-1){
                int v=lo(q),z=3*pc(neq[v]&~rem)+pc(neq[v]);
                if(z>score){best=v;score=z;}
            }
            order[k++]=best;rem^=bit(best);
        }
        for(int j=0;j<nl;++j){
            int i=k-1;while(i>=0 && !(large[j]&bit(order[i])))--i;
            assert(i>=0);int v=order[i];end[v][ne[v]++]=large[j];
        }
        if(!dfs(0))return false;
        int C[K];for(int v=0;v<g.n;++v){
            U m=seen(bit(v));assert(pc(m)==int(v!=p.d));C[v]=m?lo(m):-1;
        }
        assert(C[h]==0);
        for(int j=1;j<=p.t;++j){
            int c=pat.w[j]-'0';
            assert(C[p.l[j]]==c && C[p.r[j]]==(c?1+(c-1+delta)%3:0));
        }
        for(int v=0;v<g.n;++v)if(v!=p.d){
            U m=0;for(int j=0;j<g.d[v];++j){
                int a=g.r[v][j];if(a!=p.d)m|=bit(C[a]);
            }
            if(req&bit(v))assert(pc(m)>=3);
            if(v==h)assert((m&bit(1)) && (m&bit(1+delta)));
        }
        return true;
    }
};
bool works(const G &g,const Adj &N,const Port &p,const Pat &w){
    Search a;if(!a.run(g,N,p,w,1))return false;
    if(w.w.find_first_of("23")==string::npos)return true; // swap colors 2,3
    Search b;return b.run(g,N,p,w,2);
}
struct Item{int n,idx;Port p;Adj N;};
int main(){
    vector<G> lib[17];G o;o.n=6;
    for(int j=0;j<4;++j){
        o.add(0,2+j);o.add(1,2+(4-j)%4);
        for(int u:{2+(j+1)%4,0,2+(j+3)%4,1})o.add(2+j,u);
    }
    lib[6].push_back(o);
    const int expected[]={1,1,2,4,10,25,87,313,1357,6244,30926};
    vector<Item> sample[7];long long counts[7]{};
    mt19937 rng(1404);
    for(int n=6;n<=16;++n){
        assert(int(lib[n].size())==expected[n-6]);
        unordered_set<string> keys;vector<Item> res[7];int cnt[7]{};
        for(int idx=0;idx<(int)lib[n].size();++idx){
            const G &g=lib[n][idx];g.check();Adj N=adj(g);
            ports(g,N,[&](const Port &p){
                int t=p.t,num=++cnt[t];++counts[t];
                if(num<=48)res[t].push_back({n,idx,p,N});
                else{
                    int j=uniform_int_distribution<int>(0,num-1)(rng);
                    if(j<48)res[t][j]={n,idx,p,N};
                }
            });
            if(n<16)for(int v=0;v<n;++v)for(int i=0;i<g.d[v];++i)
                for(int j=i+2;j<g.d[v];++j)if(j-i!=g.d[v]-1){
                    G b=g.split(v,i,j);if(keys.insert(b.canon()).second)lib[n+1].push_back(b);
                }
        }
        cout<<"sphere order "<<n<<" sectors of edge lengths 3..6:";
        for(int t=3;t<=6;++t){
            cout<<" "<<cnt[t];sample[t].insert(sample[t].end(),res[t].begin(),res[t].end());
        }
        cout<<endl;
    }
    for(int t=3;t<=6;++t){
        vector<Pat> choices;
        for(int q=0;q<1<<(2*(t-1));++q){
            string w="01";int x=q;U used=3;bool bad=false;
            for(int j=2;j<=t;++j){
                int c=x&3;x>>=2;if(c==3 && !(used&4))bad=true;
                used|=bit(c);w+=char('0'+c);
            }
            if(!bad)for(int side=0;side<1<<(t-1);++side)choices.push_back({w,side});
        }
        auto rank=[](const Pat &p){
            int rep=0;U colors=0;for(int j=0;j<(int)p.w.size();++j){
                colors|=bit(p.w[j]-'0');rep+=(j>=2 && p.w[j]==p.w[j-2]);
            }
            return make_tuple(rep,pc(p.side),pc(colors),p.w,p.side);
        };
        sort(choices.begin(),choices.end(),[&](const Pat&a,const Pat&b){return rank(a)<rank(b);});
        int tried=0,scans=0;bool solved=false;
        for(auto &pat:choices){
            ++tried;bool ok=true;
            for(const auto &z:sample[t])if(!works(lib[z.n][z.idx],z.N,z.p,pat)){ok=false;break;}
            if(!ok)continue;
            ++scans;long long passed=0,failed=0;
            for(int n=6;n<=16;++n)for(int idx=0;idx<(int)lib[n].size();++idx){
                auto &g=lib[n][idx];Adj N=adj(g);
                ports(g,N,[&](const Port &p){
                    if(p.t!=t)return;
                    if(works(g,N,p,pat)){++passed;return;}
                    if(++failed<=8)sample[t].push_back({n,idx,p,N});
                });
            }
            assert(passed+failed==counts[t]);
            cout<<"full check length "<<t<<" word "<<pat.w<<" right mask "<<pat.side
                <<" passed "<<passed<<" failed "<<failed<<endl;
            if(!failed){solved=true;break;}
            if(scans==5)break;
        }
        cout<<"length "<<t<<" oriented sectors "<<counts[t]<<" patterns tried "<<tried
            <<" full scans "<<scans<<" universal certificate "<<solved<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="sector-") as tmp:
    p=Path(tmp)
    (p/"run.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","run.cpp","-o","run"],
                   cwd=p,check=True)
    subprocess.run(["./run"],cwd=p,check=True,timeout=270)
```
