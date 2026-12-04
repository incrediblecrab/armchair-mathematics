```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using C=chrono::steady_clock;
using A=array<int,8>;
using U=uint32_t;
int nb[8];
int c2(int x){return x<2?0:x*(x-1)/2;}
template<class K>struct Hash{size_t operator()(const K& x)const noexcept{
    uint64_t z=17;for(int a:x)z=z*1000003+a;return z;
}};
struct Auto{
    int n=0,e,k,root,w[48]={},row[48][48]={};
    array<int,5> total;
    vector<array<int,5>> t;
    vector<U> ends;
    vector<Auto*> sub;
    vector<array<int,5>> sym;
    vector<U> bad[2],future[2];
    unordered_map<array<int,5>,int,Hash<array<int,5>>> canon;
    long long vis=0,accepted=0;
    C::time_point dl;
    Auto(int e,int k,array<int,5> sizes,C::time_point dl):
        e(e),k(k),total(sizes),dl(dl){
        for(int a:total)n+=a;
        t.resize(2);ends.resize(2);ends[1]=1;
    }
    void prepare(){
        if(k==3)for(int s=0;s<2;++s){
            int q=total[1-s]+total[2];
            if(q!=e-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int j=0;j<=q;++j)future[s][j]=(lim-1)^((1<<j)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int h:{e+1,e+2}){
                    int j=h-r;
                    if(j>=1&&j<=e&&j!=r)mask|=1<<(j-1-(j>r));
                }
                for(int i=0;i<lim;++i)if(!(i&mask))bad[s][i]|=1u<<g;
            }
        }
        array<int,3> init{};for(int j=0;j<int(sub.size());++j)init[j]=sub[j]->root;
        root=rec(0,total,init,0,0,0,0);canon.clear();canon.rehash(0);
    }
    int rec(int p,array<int,5> rem,array<int,3> st,U g0,U g1,U r0,U r1){
        if((++vis&1048575)==0&&C::now()>dl)throw runtime_error("compile timeout");
        U gaps[]={g0,g1},rs[]={r0,r1};
        if(k==3)for(int s=0;s<2;++s)if(!bad[s].empty()){
            int h=p-(total[s]-rem[s]);
            U can=rs[s]|(rem[1-s]?future[s][h]:0u),z=bad[s][can];
            if((z&gaps[s])||(rem[s]&&!((~z)&((1u<<e)-1)&(~0u<<h))))return 0;
        }
        if(p==n){++accepted;return 1;}
        array<int,5> ch{};
        for(int a=0;a<k;++a)if(rem[a]){
            auto ns=st;bool ok=true;
            for(int j=0;j<int(sub.size());++j)if(sym[j][a]>=0){
                ns[j]=sub[j]->t[ns[j]][sym[j][a]];
                if(!ns[j]){ok=false;break;}
            }
            if(!ok)continue;
            int col=1;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(k==3?w[i]+a==1:abs(w[i]-a)>2)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=e){ok=false;break;}
                row[p+1][i]=max(row[p][i],L);col=max(col,R);
            }
            if(!ok)continue;
            U G=g0,H=g1,I=r0,J=r1;
            if(k==3){
                int h0=p-total[0]+rem[0],h1=p-total[1]+rem[1];
                if(a==0){G|=1u<<h0;J|=1u<<h1;}
                if(a==1){H|=1u<<h1;I|=1u<<h0;}
            }
            row[p+1][p]=0;w[p]=a;--rem[a];ch[a]=rec(p+1,rem,ns,G,H,I,J);++rem[a];
        }
        if(ch==array<int,5>{})return 0;
        auto [it,ins]=canon.emplace(ch,int(t.size()));
        if(ins){
            t.push_back(ch);
            U z=1;
            for(int a=0;a<k;++a)if(ch[a]){
                if(n-p==1)z|=1u<<(1+a);
                else{
                    U h=ends[ch[a]];z|=h;
                    if(n-p==2)for(int b=0;b<k;++b)if(h>>(1+b)&1)z|=1u<<(6+5*a+b);
                }
            }
            ends.push_back(z);
        }
        return it->second;
    }
};
struct Win{Auto*d;A map;U suffix;};
struct Search{
    using Q=array<int,5>;
    int m,n,e,S=1,slack;
    A mult,dx;
    int w[48]={},row[48][48]={};
    vector<unsigned char> pass;
    vector<array<signed char,8>> cost;
    vector<int> G;
    map<Q,unique_ptr<Auto>> tern,five;
    vector<Win> win;
    C::time_point dl,start;
    uint64_t nodes=0,leaves=0,closed=0;
    string hit;
    Q normalize(Q sz,Q& h){
        if(sz[0]>sz[1]){
            swap(sz[0],sz[1]);
            for(int &v:h)if(v==0||v==1)v=1-v;
        }
        return sz;
    }
    Auto* get3(Q sz){
        auto &p=tern[sz];
        if(!p){p=make_unique<Auto>(e,3,sz,dl);p->prepare();}
        return p.get();
    }
    Search(int m,int sec):m(m),n(5*m+3),e(2*m+2),slack(5*m*m+5*m+2-c2(3*m+3)),
        dl(C::now()+chrono::seconds(sec)),start(C::now()){
        for(int a=0;a<8;++a){mult[a]=(a==0||a==3||a==6)?1:m;dx[a]=S;S*=mult[a]+1;}
    }
    int red(const A& x){
        int z=0;for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!(nb[a]>>b&1))z+=x[a]*x[b];return z;
    }
    void lattice(){
        pass.resize(S);cost.resize(S);G.assign(S,100);
        for(int id=0;id<S;++id){
            A x,y,dl={},dr={};int p=0;
            for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
            if(x[6]>x[0])continue;
            if(max(0,red(x)-c2(min(n-2*m,p-m)))+max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
            int sz[256]={};bool ok=true;
            for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[__builtin_ctz(unsigned(u))];
            for(int u=1;u<256&&ok;++u)if(sz[u]>m){
                int z=0;for(int b=0;b<8;++b)z+=y[b]*max(0,sz[u&nb[b]]-m);
                if(z>m*(sz[u]-m))ok=false;
            }
            if(!ok)continue;
            pass[id]=1;
            for(int a=0;a<8;++a)for(int b=0;b<8;++b)if(nb[a]>>b&1){dl[a]+=x[b];dr[a]+=y[b];}
            for(int a=0;a<8;++a)if(y[a]){
                int rl=0,cl=0,rc=min({m,p,n-1-p}),cc=min({m,p,n-p});
                for(int s=1;s<=m;++s){
                    int ra=0,ca=0;
                    for(int b=0;b<8;++b)if(nb[a]>>b&1){
                        if(dl[b]>=s)ra+=y[b]-(b==a);
                        if(dr[b]-1>=s-1)ca+=x[b];
                    }
                    rl=max(rl,rc-s+1-ra);cl=max(cl,cc-s+1-ca);
                }
                cost[id][a]=rl+cl;
            }else cost[id][a]=-1;
        }
        G.back()=0;
        for(int i=S-2;i>=0;--i)if(pass[i])
            for(int a=0;a<8;++a)if(cost[i][a]>=0)G[i]=min(G[i],G[i+dx[a]]+cost[i][a]);
    }
    void compile(){
        for(int t:{0,2,3,7,4,6,5}){
            Q sz{},rev;
            for(int i=0;i<5;++i)sz[i]=mult[(t+i)%8];
            rev=sz;reverse(rev.begin(),rev.end());
            bool flip=rev<sz;if(flip)sz=rev;
            auto &p=five[sz];
            if(!p){
                p=make_unique<Auto>(e,5,sz,dl);
                for(Q f:{Q{0,2,2,1,-1},Q{-1,0,2,2,1},Q{0,0,2,1,1}}){
                    Q s{};for(int i=0;i<5;++i)if(f[i]>=0)s[f[i]]+=sz[i];
                    s=normalize(s,f);
                    if(s[1]>m+1&&s[0]>1)continue;
                    p->sub.push_back(get3(s));p->sym.push_back(f);
                }
                p->prepare();
                cout<<"m "<<m<<" 5-window "<<p->n<<" states "<<p->t.size()<<" words "<<p->accepted<<endl;
            }
            Win z{p.get(),{},0};z.map.fill(-1);
            for(int i=0;i<5;++i)z.map[(t+(flip?4-i:i))%8]=i;
            win.push_back(z);
        }
        // The omitted window 1..5 still supplies its two tight four-type windows.
        for(int t:{1,2}){
            Q f{0,2,2,1,-1},sz{};
            for(int i=0;i<4;++i)sz[f[i]]+=mult[(t+i)%8];
            sz=normalize(sz,f);Win z{get3(sz),{},0};z.map.fill(-1);
            for(int i=0;i<4;++i)z.map[(t+i)%8]=f[i];
            win.push_back(z);
        }
    }
    bool extend(int p,int a,int &best){
        int col=1;
        for(int i=p-1;i>=0;--i){
            row[p+1][i]=row[p][i];
            if(!(nb[w[i]]>>a&1))continue;
            int l=1+col,r=1+max(1,row[p][i]);
            best=max(best,l);if(l>=e)return false;
            row[p+1][i]=max(row[p][i],l);col=max(col,r);
        }
        row[p+1][p]=0;w[p]=a;return true;
    }
    void dfs(int p,int ix,int spent,A &rem,const array<int,9>& st,int best){
        if((++nodes&65535)==0&&C::now()>dl)throw runtime_error("search timeout");
        if(p==n-2){
            ++leaves;int b=w[n-2],c=w[n-1];
            if(extend(p,b,best)&&extend(p+1,c,best)){
                for(int i=0;i<n;++i)hit+=char('0'+w[i]);
                cout<<"HIT "<<hit<<" maximum "<<best<<endl;
            }
            return;
        }
        for(int a=0;a<8;++a)if(rem[a]){
            int y=ix+dx[a],s=spent+cost[ix][a];
            if(!pass[y]||s+G[y]>slack)continue;
            auto z=st;bool ok=true;
            for(int j=0;j<int(win.size());++j){
                auto &u=win[j];int c=u.map[a];
                if(c>=0){z[j]=u.d->t[z[j]][c];if(!(u.d->ends[z[j]]&u.suffix)){ok=false;break;}}
            }
            if(!ok)continue;
            int d=best;if(!extend(p,a,d))continue;
            --rem[a];dfs(p+1,y,s,rem,z,d);++rem[a];if(!hit.empty())return;
        }
    }
    void run(){
        lattice();compile();array<int,9> st;
        for(int j=0;j<int(win.size());++j)st[j]=win[j].d->root;
        for(int c:{6,3,1,2,4,5,7}){
            for(int b=0;b<8;++b){
                if(b==c&&mult[c]<2)continue;
                int x=S-1-dx[c],y=x-dx[b];
                if(!pass[x]||!pass[y]||cost[y][b]+cost[x][c]>slack){++closed;continue;}
                bool ok=true;
                for(auto &u:win){
                    int B=u.map[b],D=u.map[c];
                    int code=B<0?(D<0?0:1+D):D<0?1+B:6+5*B+D;
                    u.suffix=1u<<code;
                    if(!(u.d->ends[u.d->root]&u.suffix))ok=false;
                }
                if(ok){
                    A rem=mult;--rem[b];--rem[c];w[n-2]=b;w[n-1]=c;
                    dfs(0,0,0,rem,st,1);
                }
                if(!hit.empty())return;
                ++closed;
            }
            cout<<"m "<<m<<" finished last letter "<<c<<" suffix pairs "<<closed<<" visited "<<nodes
                <<" leaves "<<leaves<<" seconds "<<chrono::duration<double>(C::now()-start).count()<<endl;
        }
        cout<<"m "<<m<<" EXCLUDED by forward five-window search; nodes "<<nodes<<endl;
    }
};
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b){int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;}
    for(auto [m,s]:{pair<int,int>{6,17},{7,253}}){
        Search a(m,s);
        try{a.run();}catch(const runtime_error& e){cout<<"m "<<m<<" INCOMPLETE "<<e.what()
            <<" closed suffix pairs "<<a.closed<<" nodes "<<a.nodes<<" leaves "<<a.leaves<<endl;}
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"suffix")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
