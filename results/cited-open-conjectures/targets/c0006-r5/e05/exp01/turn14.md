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
using C=chrono::steady_clock;
int nb[8];
int c2(int x){return x<2?0:x*(x-1)/2;}
struct Hash{size_t operator()(const T& t)const noexcept{
    return (uint64_t(t[0])*1000003+t[1])*1000033+t[2];
}};
struct DFA{
    int e,n,w[32]{},row[32][32]{},root;T tot;
    vector<T> tr;vector<U> tails;
    unordered_map<T,int,Hash> canon;
    vector<unsigned> bad[2],future[2];
    DFA(int e,T t):e(e),n(t[0]+t[1]+t[2]),tot(t){
        tr.resize(2);tails={0,1};
        for(int s=0;s<2;++s){
            int q=tot[1-s]+tot[2];
            if(q!=e-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int k=0;k<=q;++k)future[s][k]=(lim-1)^((1<<k)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int h:{e+1,e+2}){
                    int j=h-r;if(j>=1&&j<=e&&j!=r)mask|=1<<(j-1-(j>r));
                }
                for(int i=0;i<lim;++i)if(!(i&mask))bad[s][i]|=1u<<g;
            }
        }
        root=build(0,T{},0,0,0,0);canon.clear();canon.rehash(0);
    }
    int build(int p,T cnt,unsigned g0,unsigned g1,unsigned r0,unsigned r1){
        unsigned gaps[]={g0,g1},reds[]={r0,r1};
        for(int s=0;s<2;++s)if(!bad[s].empty()){
            int k=p-cnt[s];
            unsigned can=reds[s]|(cnt[1-s]<tot[1-s]?future[s][k]:0u),z=bad[s][can];
            if((z&gaps[s])||(cnt[s]<tot[s]&&!((~z)&((1u<<e)-1)&(~0u<<k))))return 0;
        }
        if(p==n)return 1;
        T ch{};
        for(int a=0;a<3;++a)if(cnt[a]<tot[a]){
            int col=1;bool ok=true;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(w[i]+a==1)continue;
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
                U k=tails[ch[a]];mask|=k;
                if(n-p==1)mask|=U(1)<<(1+a);
                if(n-p==2)mask|=((k>>1)&7)<<(4+3*a);
                if(n-p==3)mask|=((k>>4)&511)<<(13+9*a);
            }
            tails.push_back(mask);
        }
        return it->second;
    }
};
struct Win{A h;DFA* d;U mask;};
struct Local{
    unsigned short rule[20]{};
    unsigned char dom[20]{},left=0,right=0;
};
struct Q{
    A type,red;
    int m,q,pos[20][2],np[20];
    Q(int m,T abc):m(m),q(2*m+1){
        type.fill(-1);
        for(int i=0;i<3;++i)type[abc[i]]=i;
        for(int a=0;a<8;++a){
            red[a]=0;
            for(int i=0;i<3;++i)if(!(nb[a]>>abc[i]&1))red[a]|=1<<i;
        }
        for(int g=0;g<=q;++g){
            int r=g+1;np[g]=0;
            for(int sum:{q+2,q+3}){
                int z=sum-r;if(z<1||z>q+1||z==r)continue;
                pos[g][np[g]++]=z-1-(z>r);
            }
            if(np[g]==2&&pos[g][0]+1!=pos[g][1])throw runtime_error("rank error");
        }
    }
    bool push(Local& s,int a,bool front){
        if(type[a]>=0){
            int i=front?s.left++:q-1-s.right++;
            s.dom[i]&=1<<type[a];return s.dom[i]!=0;
        }
        if(red[a]==7)return true;
        int g=front?s.left:q-s.right,i=pos[g][0];
        if(np[g]==1){s.dom[i]&=red[a];return s.dom[i]!=0;}
        unsigned mask=0;
        for(int x=0;x<3;++x)for(int y=0;y<3;++y)
            if(red[a]&((1<<x)|(1<<y)))mask|=1<<(3*x+y);
        s.rule[i+1]&=mask;return s.rule[i+1]!=0;
    }
    // A bit k records that k letters of type 0 can have occurred. The
    // other coordinates are the last type and whether the singleton was used.
    bool viable(const Local& s){
        unsigned v[2][3]{};
        for(int a=0;a<3;++a)if(s.dom[0]>>a&1)v[a==2][a]=1u<<(a==0);
        for(int i=1;i<q;++i){
            unsigned z[2][3]{},r=s.rule[i];
            for(int a=0;a<3;++a)if(s.dom[i]>>a&1){
                for(int h=0;h<=1-(a==2);++h){
                    unsigned u=0;
                    for(int b=0;b<3;++b)if(r>>(3*b+a)&1)u|=v[h][b];
                    z[h+(a==2)][a]=u<<(a==0);
                }
            }
            for(int h=0;h<2;++h)for(int a=0;a<3;++a)v[h][a]=z[h][a];
        }
        return ((v[1][0]|v[1][1]|v[1][2])>>m)&1;
    }
};
struct Search{
    int m,n,e,S=1,slack,suf[3],w[48]{},row[48][48]{};
    A mult,dx;vector<unsigned char> pass;
    vector<array<signed char,8>> cost;vector<int> G;
    map<T,unique_ptr<DFA>> df;vector<Win> win;vector<Q> qs;
    C::time_point start,dl;
    U nodes=0,closed=0,qreject=0,leaves=0;
    string hit;
    Search(int m,int sec):m(m),n(5*m+3),e(2*m+2),slack(5*m*m+5*m+2-c2(3*m+3)),
        start(C::now()),dl(start+chrono::seconds(sec)){
        for(int a=0;a<8;++a){mult[a]=(a==0||a==3||a==6)?1:m;dx[a]=S;S*=mult[a]+1;}
    }
    double elapsed(){return chrono::duration<double>(C::now()-start).count();}
    int red(const A& x){
        int z=0;for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!(nb[a]>>b&1))z+=x[a]*x[b];return z;
    }
    void lattice(){
        pass.resize(S);cost.resize(S);G.assign(S,100);G.back()=0;
        for(int id=0;id<S;++id){
            A x,y,dl{},dr{};int p=0;
            for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
            if(x[6]>x[0])continue;
            if(max(0,red(x)-c2(min(n-2*m,p-m)))+max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
            int sz[256]{};bool ok=true;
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
        for(int i=S-2;i>=0;--i)if(pass[i])
            for(int a=0;a<8;++a)if(cost[i][a]>=0)G[i]=min(G[i],G[i+dx[a]]+cost[i][a]);
    }
    void compile(){
        vector<int> cl;
        for(int u=1;u<256;++u){
            bool ok=true;int size=0;T abc{};int k=0;
            for(int a=0;a<8;++a)if(u>>a&1){if(u&~nb[a])ok=false;size+=mult[a];}
            if(!ok)continue;
            cl.push_back(u);
            if(size==e-1){
                for(int a=0;a<8;++a)if((u>>a&1)&&mult[a]==m)abc[k++]=a;
                for(int a=0;a<8;++a)if((u>>a&1)&&mult[a]==1)abc[k++]=a;
                qs.emplace_back(m,abc);
            }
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
            auto &d=df[size];if(!d)d=make_unique<DFA>(e,size);
            win.push_back({h,d.get(),0});
        }
        cout<<"m "<<m<<" ternary windows "<<win.size()<<" tight cliques "<<qs.size()
            <<" setup seconds "<<elapsed()<<endl;
    }
    bool append(int p,int a,int& mx){
        int col=1;
        for(int i=p-1;i>=0;--i){
            row[p+1][i]=row[p][i];if(!(nb[a]>>w[i]&1))continue;
            int l=1+col,r=1+max(1,row[p][i]);mx=max(mx,l);if(l>=e)return false;
            row[p+1][i]=max(row[p][i],l);col=max(col,r);
        }
        w[p]=a;row[p+1][p]=0;return true;
    }
    using States=array<int,64>;
    using Locals=array<Local,7>;
    void dfs(int p,int id,int spent,A& rem,const States& st,const Locals& loc,int mx){
        if((++nodes&8191)==0&&C::now()>dl)throw runtime_error("time limit");
        if(p==n-3){
            ++leaves;for(int a:suf)if(!append(p++,a,mx))return;
            for(int i=0;i<n;++i)hit+=char('0'+w[i]);cout<<"HIT "<<hit<<" maximum "<<mx<<endl;return;
        }
        for(int a=0;a<8;++a)if(rem[a]){
            int j=id+dx[a],s=spent+cost[id][a];
            if(!pass[j]||s+G[j]>slack)continue;
            States z=st;bool ok=true;
            for(int k=0;k<int(win.size());++k){
                auto &u=win[k];int c=u.h[a];if(c<0)continue;
                z[k]=u.d->tr[z[k]][c];if(!(u.d->tails[z[k]]&u.mask)){ok=false;break;}
            }
            if(!ok)continue;
            int best=mx;if(!append(p,a,best))continue;
            // Test the actual known suffix as well, without any unknown vertices.
            int b2=best;for(int h=0;h<3&&ok;++h)ok=append(p+1+h,suf[h],b2);
            if(!ok)continue;
            Locals copy=loc;
            for(int k=0;k<int(qs.size());++k){
                auto &q=qs[k];if(q.red[a]==7&&q.type[a]<0)continue;
                if(!q.push(copy[k],a,true)||!q.viable(copy[k])){ok=false;break;}
            }
            if(!ok){++qreject;continue;}
            --rem[a];dfs(p+1,j,s,rem,z,copy,best);++rem[a];if(!hit.empty())return;
        }
    }
    void run(){
        lattice();compile();States init{};for(int k=0;k<int(win.size());++k)init[k]=win[k].d->root;
        for(int c:{6,3,1,2,4,5,7}){
            for(int b=0;b<8;++b)for(int a=0;a<8;++a){
                A rem=mult;--rem[a];--rem[b];--rem[c];if(*min_element(rem.begin(),rem.end())<0)continue;
                int ix=S-1;bool ok=true;
                for(int h:{c,b,a}){ix-=dx[h];if(!pass[ix]||G[ix]>slack)ok=false;}
                suf[0]=a;suf[1]=b;suf[2]=c;
                if(ok)for(auto &u:win){
                    int k=0;for(int h:suf)if(u.h[h]>=0)k=3*k+1+u.h[h];
                    u.mask=U(1)<<k;if(!(u.d->tails[u.d->root]&u.mask)){ok=false;break;}
                }
                Locals loc{};
                if(ok)for(int k=0;k<int(qs.size());++k){
                    auto &s=loc[k];fill(s.dom,s.dom+20,7);fill(s.rule,s.rule+20,511);
                    for(int h:{c,b,a})if(!qs[k].push(s,h,false))ok=false;
                    if(!ok||!qs[k].viable(s)){ok=false;break;}
                }
                if(ok)dfs(0,0,0,rem,init,loc,1);
                if(!hit.empty())return;
                ++closed;
            }
            cout<<"m "<<m<<" closed last "<<c<<" nodes "<<nodes<<" q rejects "<<qreject
                <<" seconds "<<elapsed()<<endl;
        }
        cout<<"m "<<m<<" EXCLUDED; closed "<<closed<<" suffix triples, nodes "<<nodes
            <<" leaves "<<leaves<<endl;
    }
};
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b){
        int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;
    }
    for(auto [m,s]:{pair<int,int>{6,12},{7,26},{8,233}}){
        Search x(m,s);try{x.run();}catch(const runtime_error& e){
            cout<<"m "<<m<<" INCOMPLETE "<<e.what()<<" suffix triples closed "<<x.closed
                <<" nodes "<<x.nodes<<" leaves "<<x.leaves<<endl;
        }
        if(!x.hit.empty())break;
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"clique_rank")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
