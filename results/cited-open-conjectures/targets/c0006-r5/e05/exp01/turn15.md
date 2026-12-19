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
using A=array<int,8>;
using T=array<int,3>;
using U=uint64_t;
using Clock=chrono::steady_clock;
constexpr int m=8,n=43,e=18;
int nb[8],mult[8]={1,m,m,1,m,m,1,m},dx[8],S=1;
int c2(int x){return x<2?0:x*(x-1)/2;}
int bit(int x){return __builtin_ctz(unsigned(x));}
struct H{size_t operator()(const T& t)const noexcept{
    return (uint64_t(t[0])*1000003+t[1])*1000033+t[2];
}};
struct DFA{
    T tot;
    int len,root,w[32]{},row[32][32]{};
    vector<T> tr;
    vector<U> tails;
    unordered_map<T,int,H> canon;
    vector<unsigned> bad[2],future[2];
    DFA(T t):tot(t),len(t[0]+t[1]+t[2]){
        tr.resize(2);tails={0,1};
        for(int s=0;s<2;++s){
            int q=tot[1-s]+tot[2];if(q!=e-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int j=0;j<=q;++j)future[s][j]=(lim-1)^((1<<j)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int h:{e+1,e+2}){
                    int j=h-r;if(j>=1&&j<=e&&j!=r)mask|=1<<(j-1-(j>r));
                }
                for(int i=0;i<lim;++i)if(!(i&mask))bad[s][i]|=1u<<g;
            }
        }
        root=build(0,T{},0,0,0,0);
        canon.clear();canon.rehash(0);
    }
    int build(int p,T cnt,unsigned g0,unsigned g1,unsigned r0,unsigned r1){
        unsigned gaps[]={g0,g1},reds[]={r0,r1};
        for(int s=0;s<2;++s)if(!bad[s].empty()){
            int k=p-cnt[s];
            unsigned can=reds[s]|(cnt[1-s]<tot[1-s]?future[s][k]:0u),z=bad[s][can];
            if((z&gaps[s])||(cnt[s]<tot[s]&&!((~z)&((1u<<e)-1)&(~0u<<k))))return 0;
        }
        if(p==len)return 1;
        T ch{};
        for(int a=0;a<3;++a)if(cnt[a]<tot[a]){
            int col=1;bool ok=true;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];if(w[i]+a==1)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=e){ok=false;break;}
                row[p+1][i]=max(row[p][i],L);col=max(col,R);
            }
            if(!ok)continue;
            unsigned G=g0,H=g1,I=r0,J=r1;
            if(a==0){G|=1u<<(p-cnt[0]);J|=1u<<(p-cnt[1]);}
            if(a==1){H|=1u<<(p-cnt[1]);I|=1u<<(p-cnt[0]);}
            row[p+1][p]=0;w[p]=a;++cnt[a];ch[a]=build(p+1,cnt,G,H,I,J);--cnt[a];
        }
        if(ch==T{})return 0;
        auto [it,ins]=canon.emplace(ch,int(tr.size()));
        if(ins){
            tr.push_back(ch);U mask=1;
            for(int a=0;a<3;++a)if(ch[a]){
                U z=tails[ch[a]];mask|=z;
                if(len-p==1)mask|=U(1)<<(1+a);
                if(len-p==2)mask|=((z>>1)&7)<<(4+3*a);
                if(len-p==3)mask|=((z>>4)&511)<<(13+9*a);
            }
            tails.push_back(mask);
        }
        return it->second;
    }
};
struct Win{A h;DFA* d;U mask;};
map<T,unique_ptr<DFA>> df;
vector<Win> win;
vector<int> cl,tight;
vector<unsigned char> pass;
vector<array<signed char,8>> cost;
vector<int> G;
int red(const A& x){
    int z=0;for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!(nb[a]>>b&1))z+=x[a]*x[b];return z;
}
constexpr int slack=11;
void setup(){
    for(int a=0;a<8;++a){
        dx[a]=S;S*=mult[a]+1;
        for(int b=0;b<8;++b){int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;}
    }
    pass.resize(S);cost.resize(S);G.assign(S,100);G.back()=0;
    for(int id=0;id<S;++id){
        A x,y,dl{},dr{};int p=0;
        for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
        if(x[6]>x[0])continue;
        if(max(0,red(x)-c2(min(n-2*m,p-m)))+max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
        int sz[256]{};bool ok=true;
        for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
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
    for(int i=S-2;i>=0;--i)if(pass[i])
        for(int a=0;a<8;++a)if(cost[i][a]>=0)G[i]=min(G[i],G[i+dx[a]]+cost[i][a]);
    for(int u=1;u<256;++u){
        bool ok=true;int size=0;
        for(int a=0;a<8;++a)if(u>>a&1){if(u&~nb[a])ok=false;size+=mult[a];}
        if(ok){cl.push_back(u);if(size==e-1)tight.push_back(u);}
    }
    for(int u:cl)for(int v:cl)if(u<v&&(u&v)&&(u&~v)&&(v&~u)){
        A h;T size{};
        for(int a=0;a<8;++a){
            h[a]=((u&~v)>>a&1)?0:((v&~u)>>a&1)?1:((u&v)>>a&1)?2:-1;
            if(h[a]>=0)size[h[a]]+=mult[a];
        }
        if(size[0]>size[1]){
            swap(size[0],size[1]);for(int &x:h)if(x==0||x==1)x=1-x;
        }
        if(size[0]+size[1]+size[2]<e||size[1]+size[2]!=e-1)continue;
        if(size[0]>1&&size!=T{m,m,m+1})continue;
        if(size[1]>m+1)continue;
        auto &d=df[size];if(!d)d=make_unique<DFA>(size);
        win.push_back({h,d.get(),0});
    }
}
U visited,leaves,forced;
int w[48],suf[3],rows[48][48],length[48];
Clock::time_point start;
double sec(){return chrono::duration<double>(Clock::now()-start).count();}
bool append(int p,int a){
    int col=1,d=length[p];
    for(int i=p-1;i>=0;--i){
        rows[p+1][i]=rows[p][i];if(!(nb[a]>>w[i]&1))continue;
        int l=1+col,r=1+max(1,rows[p][i]);d=max(d,l);if(l>=e)return false;
        rows[p+1][i]=max(rows[p][i],l);col=max(col,r);
    }
    rows[p+1][p]=0;w[p]=a;length[p+1]=d;return true;
}
// Examine a forced subsequence: prefix, remaining vertices in a blue
// clique Q, suffix. The unknown letters have all edges inside Q, and
// an edge to a fixed vertex whenever it is blue to every remaining type.
// Reuse the prefix inward DP. Try the full Q and the subcliques on
// which compatibility at the boundary can be better.
bool forced_path(int p,const A& rem){
    int qmask=0;
    for(int a=0;a<8;++a)if(rem[a])qmask|=1<<a;
    U done[4]{};
    auto test=[&](int Q){
        Q&=qmask;
        if(!Q||(done[Q/64]>>(Q%64)&1))return false;
        done[Q/64]|=U(1)<<(Q%64);
        int q=0,compat=255;
        for(int u=Q;u;u&=u-1){int a=bit(u);q+=rem[a];compat&=nb[a];}
        if(q+p+3<e)return false;
        // A sufficient lower bound from combining a clique on the left
        // with its universally compatible middle clique is immediate.
        int r[48],t=p;
        copy(rows[p],rows[p]+p,r);
        for(int j=0;j<q;++j){
            int col=1;
            for(int i=t-1;i>=0;--i){
                if(i<p&&!(compat>>w[i]&1))continue;
                int l=1+col;if(l>=e)return true;
                int h=1+max(1,r[i]);r[i]=max(r[i],l);col=max(col,h);
            }
            r[t++]=0;
        }
        for(int j=0;j<3;++j){
            int a=suf[j],col=1;
            for(int i=t-1;i>=0;--i){
                int b=i<p?w[i]:i<p+q?8:suf[i-p-q];
                if(b==8?!(compat>>a&1):!(nb[a]>>b&1))continue;
                int l=1+col;if(l>=e)return true;
                int h=1+max(1,r[i]);r[i]=max(r[i],l);col=max(col,h);
            }
            r[t++]=0;
        }
        return false;
    };
    for(int Q:tight)if(test(Q))return true;
    for(int Q:cl)if(test(Q))return true;
    return false;
}
using State=array<int,32>;
bool dfs(int p,int id,int spent,A& rem,const State& st){
    if((++visited&8191)==0&&sec()>275)throw runtime_error("timeout");
    if(p==n-3){
        ++leaves;for(int a:suf)if(!append(p++,a))return false;
        cout<<"HIT ";for(int i=0;i<n;++i)cout<<w[i];cout<<" max "<<length[n]<<endl;return true;
    }
    if(p>=3&&forced_path(p,rem)){++forced;return false;}
    for(int a=0;a<8;++a)if(rem[a]){
        int j=id+dx[a],s=spent+cost[id][a];if(!pass[j]||s+G[j]>slack)continue;
        State z=st;bool ok=true;
        for(int k=0;k<int(win.size());++k){
            auto &u=win[k];int c=u.h[a];if(c<0)continue;
            z[k]=u.d->tr[z[k]][c];if(!(u.d->tails[z[k]]&u.mask)){ok=false;break;}
        }
        if(!ok||!append(p,a))continue;
        --rem[a];if(dfs(p+1,j,s,rem,z))return true;++rem[a];
    }
    return false;
}
int main(){
    start=Clock::now();setup();length[0]=1;
    cout<<"m 8 setup "<<sec()<<" windows "<<win.size()<<endl;
    State init{};for(int k=0;k<int(win.size());++k)init[k]=win[k].d->root;
    for(int c:{4,5,7,6,3,1,2}){
        int complete=0;
        try{
            for(int b=0;b<8;++b){
                for(int a=0;a<8;++a){
                    A rem;copy(mult,mult+8,rem.begin());--rem[a];--rem[b];--rem[c];
                    if(*min_element(rem.begin(),rem.end())<0)continue;
                    int ix=S-1;bool ok=true;
                    for(int h:{c,b,a}){ix-=dx[h];if(!pass[ix]||G[ix]>slack)ok=false;}
                    suf[0]=a;suf[1]=b;suf[2]=c;
                    if(ok)for(auto &u:win){
                        int k=0;for(int h:suf)if(u.h[h]>=0)k=3*k+1+u.h[h];
                        u.mask=U(1)<<k;if(!(u.d->tails[u.d->root]&u.mask)){ok=false;break;}
                    }
                    if(ok&&dfs(0,0,0,rem,init))return 0;
                    ++complete;
                }
                cout<<"closed final pair "<<b<<c<<" nodes "<<visited<<" forced "<<forced
                    <<" time "<<sec()<<endl;
            }
        }catch(const runtime_error& ex){
            cout<<"INCOMPLETE "<<ex.what()<<" on last "<<c<<" triples closed "<<complete<<endl;return 0;
        }
        cout<<"EXCLUDED m=8 last="<<c<<" triples "<<complete<<" leaves "<<leaves<<endl;
    }
    cout<<"EXCLUDED m=8 all orders"<<endl;
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"forced")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
