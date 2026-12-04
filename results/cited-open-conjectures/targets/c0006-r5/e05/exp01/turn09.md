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
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using A=array<int,8>;
using T=array<int,3>;
using U=uint32_t;
using Clock=chrono::steady_clock;
int nb[8];
int bit(int x){return __builtin_ctz(unsigned(x));}
int c2(int x){return x<2?0:x*(x-1)/2;}
struct Hash{
    size_t operator()(const T& t) const noexcept {
        return (uint64_t(t[0])*1000003+t[1])*1000033+t[2];
    }
};
struct Node{T left,right;};
struct DFA{
    int ell,n;
    T total;
    int w[32]={},row[32][32]={};
    vector<U> bad[2],future[2];
    vector<Node> nodes;
    unordered_map<T,int,Hash> canon;
    int root;
    long long accepted=0;
    int intern(T ch){
        if(ch==T{})return 0;
        auto [it,ins]=canon.emplace(ch,int(nodes.size()));
        if(ins){
            if(nodes.size()>2800000)throw runtime_error("quotient memory budget");
            nodes.push_back({ch,{-1,-1,-1}});
        }
        return it->second;
    }
    DFA(int e,T sizes):ell(e),n(sizes[0]+sizes[1]+sizes[2]),total(sizes){
        nodes.resize(2);
        for(int s=0;s<2;++s){
            int q=total[1-s]+total[2];
            if(q!=ell-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int k=0;k<=q;++k)future[s][k]=(lim-1)^((1<<k)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int sum:{ell+1,ell+2}){
                    int z=sum-r;
                    if(z>=1&&z<=ell&&z!=r)mask|=1<<(z-1-(z>r));
                }
                for(int h=0;h<lim;++h)if(!(h&mask))bad[s][h]|=1u<<g;
            }
        }
        root=build(0,T{},0,0,0,0);
    }
    int build(int p,T count,U g0,U g1,U r0,U r1){
        U gaps[]={g0,g1},reds[]={r0,r1};
        for(int s=0;s<2;++s)if(!bad[s].empty()){
            int k=p-count[s];
            U can=reds[s]|(count[1-s]<total[1-s]?future[s][k]:0u);
            U illegal=bad[s][can];
            if((illegal&gaps[s]) ||
               (count[s]<total[s] && !((~illegal)&(((1u<<ell)-1)&(~0u<<k)))))return 0;
        }
        if(p==n){++accepted;return 1;}
        T children{};
        for(int a=0;a<3;++a)if(count[a]<total[a]){
            int col=1;
            bool fail=false;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(a+w[i]==1)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=ell){fail=true;break;}
                row[p+1][i]=max(row[p][i],L);
                col=max(col,R);
            }
            if(fail)continue;
            row[p+1][p]=0;w[p]=a;
            U G=g0,H=g1,I=r0,J=r1;
            if(a==0){G|=1u<<(p-count[0]);J|=1u<<(p-count[1]);}
            if(a==1){H|=1u<<(p-count[1]);I|=1u<<(p-count[0]);}
            ++count[a];children[a]=build(p+1,count,G,H,I,J);--count[a];
        }
        return intern(children);
    }
    // State for the residual language {s : s followed by a is allowed}.
    int right(int v,int a){
        if(v<2)return 0;
        int z=nodes[v].right[a];
        if(z>=0)return z;
        T ch=nodes[v].left;
        if(find(ch.begin(),ch.end(),1)!=ch.end())z=ch[a];
        else{
            for(auto &k:ch)k=right(k,a);
            z=intern(ch);
        }
        return nodes[v].right[a]=z;
    }
};
int red(const A& x){
    int z=0;
    for(int a=0;a<8;++a)for(int b=0;b<a;++b)if(!(nb[a]>>b&1))z+=x[a]*x[b];
    return z;
}
struct Search{
    int m,n,ell,slack,S=1;
    A mult,dx,digit[8];
    vector<unsigned char> pass;
    vector<array<signed char,8>> cost;
    vector<int> F,G;
    map<T,unique_ptr<DFA>> automata;
    DFA* D[8];
    int w[48]={};
    long long visited=0,proj=0,path=0,loss=0,leaves=0;
    Clock::time_point deadline;
    string winner;
    Search(int m,int sec):m(m),n(5*m+3),ell(2*m+2),
        slack(5*m*m+5*m+2-c2(3*m+3)),deadline(Clock::now()+chrono::seconds(sec)){
        for(int a=0;a<8;++a){
            mult[a]=(a==0||a==3||a==6)?1:m;dx[a]=S;S*=mult[a]+1;
        }
    }
    void corridor(){
        pass.resize(S);cost.resize(S);F.assign(S,99);G.assign(S,99);
        for(int id=0;id<S;++id){
            A x,y,dl={},dr={};int p=0;
            for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);p+=x[a];y[a]=mult[a]-x[a];}
            if(x[6]>x[0])continue;
            if(max(0,red(x)-c2(min(n-2*m,p-m)))+
               max(0,red(y)-c2(min(n-2*m,n-p-m)))>slack)continue;
            int sz[256]={};bool ok=true;
            for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
            for(int u=1;u<256&&ok;++u)if(sz[u]>m){
                int z=0;for(int b=0;b<8;++b)z+=y[b]*max(0,sz[u&nb[b]]-m);
                if(z>m*(sz[u]-m))ok=false;
            }
            if(!ok)continue;
            pass[id]=1;
            for(int a=0;a<8;++a)for(int b=0;b<8;++b)if(nb[a]>>b&1){
                dl[a]+=x[b];dr[a]+=y[b];
            }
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
        F[0]=G.back()=0;
        for(int i=0;i<S;++i)if(pass[i]&&F[i]<=slack)
            for(int a=0;a<8;++a)if(cost[i][a]>=0&&pass[i+dx[a]])
                F[i+dx[a]]=min(F[i+dx[a]],F[i]+cost[i][a]);
        for(int i=S-2;i>=0;--i)if(pass[i])
            for(int a=0;a<8;++a)if(cost[i][a]>=0)
                G[i]=min(G[i],G[i+dx[a]]+cost[i][a]);
        for(int i=0;i<S;++i)pass[i]=pass[i]&&F[i]+G[i]<=slack;
    }
    int longest(int l,int r,const A& mid,bool compress){
        int overall=1;
        for(int t=0;t<(compress?8:1);++t){
            int q=0,compat=255,h=0,z[48],b[9];
            copy(nb,nb+8,b);
            if(compress){
                for(int j=0;j<3;++j){
                    int a=(t+j)%8;q+=mid[a];
                    if(mid[a])compat&=nb[a];
                }
                if(!q)continue;
            }
            for(int a=0;a<8;++a)if(compat>>a&1)b[a]|=256;
            b[8]=compat|256;
            for(int i=0;i<l;++i)z[h++]=w[i];
            for(int i=0;i<q;++i)z[h++]=8;
            for(int i=r;i<n;++i)z[h++]=w[i];
            int col[48]={};
            for(int i=h-2;i>=0;--i){
                int row=1;
                for(int j=i+1;j<h;++j)if(b[z[i]]>>z[j]&1){
                    int L=1+max(1,col[j]),R=1+row;
                    overall=max(overall,L);if(compress&&overall>=ell)return overall;
                    row=max(row,L);col[j]=max(col[j],R);
                }
            }
        }
        return overall;
    }
    void dfs(int l,int r,int ix,int iy,int spent,A &mid,const A& state){
        if((++visited&8191)==0&&Clock::now()>deadline)throw runtime_error("time limit");
        if(l==r){
            ++leaves;int d=longest(l,r,mid,false);
            if(d<ell){for(int i=0;i<n;++i)winner+=char('0'+w[i]);}
            return;
        }
        if(l+n-r>=2 && longest(l,r,mid,true)>=ell){++path;return;}
        bool left=l<=n-r;
        for(int a=0;a<8;++a)if(mid[a]){
            int x=ix+(left?dx[a]:0),y=iy-(left?0:dx[a]);
            if(!pass[x]||!pass[y])continue;
            int s=spent+cost[left?ix:y][a];
            if(s+max({0,F[y]-F[x],G[x]-G[y]})>slack){++loss;continue;}
            A z=state;
            bool ok=true;
            for(int t=0;t<8;++t){
                int c=digit[t][a];if(c<0)continue;
                z[t]=left?D[t]->nodes[z[t]].left[c]:D[t]->right(z[t],c);
                if(!z[t]){ok=false;break;}
            }
            if(!ok){++proj;continue;}
            --mid[a];w[left?l:r-1]=a;
            dfs(l+left,r-!left,x,y,s,mid,z);
            ++mid[a];if(!winner.empty())return;
        }
    }
    void run(){
        corridor();A init;
        for(int t=0;t<8;++t){
            int x=t,y=(t+3)%8,c=(t+1)%8,d=(t+2)%8;
            if(mult[x]>mult[y])swap(x,y);
            T sizes{mult[x],mult[y],mult[c]+mult[d]};
            auto &ptr=automata[sizes];
            if(!ptr){
                ptr=make_unique<DFA>(ell,sizes);
                cout<<"m "<<m<<" projection "<<sizes[0]<<","<<sizes[1]<<","<<sizes[2]
                    <<" accepted "<<ptr->accepted<<" DFA "<<ptr->nodes.size()<<endl;
            }
            D[t]=ptr.get();digit[t].fill(-1);
            digit[t][x]=0;digit[t][y]=1;digit[t][c]=digit[t][d]=2;init[t]=ptr->root;
        }
        A mid=mult;
        string status;
        try{dfs(0,n,0,S-1,0,mid,init);status=winner.empty()?"EXCLUDED":"HIT";}
        catch(const runtime_error &e){status=e.what();}
        cout<<"m "<<m<<" "<<status<<" nodes "<<visited<<" projection rejects "<<proj
            <<" clique-path rejects "<<path<<" extra loss rejects "<<loss<<" leaves "<<leaves;
        if(winner.size()){
            A empty{};cout<<" word "<<winner<<" exact max "<<longest(n,n,empty,false);
        }
        cout<<" bidirectional DFA sizes";for(auto &p:automata)cout<<" "<<p.second->nodes.size();
        cout<<endl;
    }
};
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b){
        int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;
    }
    for(auto [m,seconds]:{pair<int,int>{6,18},{7,115},{8,133}}){
        Search s(m,seconds);s.run();if(!s.winner.empty())break;
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"join")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
