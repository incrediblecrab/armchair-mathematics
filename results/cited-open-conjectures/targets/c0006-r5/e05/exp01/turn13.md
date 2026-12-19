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
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using C=chrono::steady_clock;
using U=uint64_t;
using A=array<int,8>;
int m,n,E,nb[8],mult[8],dx[8],S;
vector<unsigned char> pass;
C::time_point deadline;
U globalnodes,queries,work,uncertain,closed,leaves;
string hit;
int bit(int x){return __builtin_ctz(unsigned(x));}
int c2(int x){return x<2?0:x*(x-1)/2;}
void tick(){if(C::now()>deadline)throw runtime_error("time limit");}

struct Local{
    int K,N=0,adj[5]{},tot[5]{},last[2]{},ns=0,cq[8]{},nq=0;
    int pre[45]{},rem[5]{},row[45][45]{};
    int budget,limit;
    unordered_map<U,bool> memo;
    Local(vector<int> t,bool tern):K(t.size()){
        for(int a=0;a<K;++a){
            tot[a]=t[a];N+=t[a];
            for(int b=0;b<K;++b)if(tern?(a+b!=1):(abs(a-b)<=2))adj[a]|=1<<b;
        }
        for(int q=1;q<(1<<K);++q){
            bool ok=true;int size=0;
            for(int a=0;a<K;++a)if(q>>a&1){size+=tot[a];if(q&~adj[a])ok=false;}
            if(ok&&size==E-1)cq[nq++]=q;
        }
    }
    void suffix(vector<int> x){
        ns=x.size();for(int j=0;j<ns;++j)last[j]=x[j];memo.clear();
    }
    bool append(int p,int a){
        int col=1;
        for(int i=p-1;i>=0;--i){
            row[p+1][i]=row[p][i];
            if(!(adj[a]>>pre[i]&1))continue;
            int l=1+col,r=1+max(1,row[p][i]);
            if(l>=E)return false;
            row[p+1][i]=max(row[p][i],l);col=max(col,r);
        }
        row[p+1][p]=0;pre[p]=a;return true;
    }
    bool necessary(int p){
        // The unknown Q ranks form one contiguous interval. At known ranks
        // the possible type is a singleton, otherwise use all remaining Q types.
        int ranks[32],gaps[48],letters[48];
        for(int h=0;h<nq;++h){
            int q=cq[h],r=0,k=0,pool=0,left=0;
            for(int i=0;i<p;++i){
                int a=pre[i];
                if(q>>a&1)ranks[r++]=1<<a;
                else {gaps[k]=r;letters[k++]=a;}
            }
            for(int a=0;a<K;++a)if((q>>a&1)&&rem[a]){
                pool|=1<<a;left+=rem[a];
            }
            for(int j=0;j<left;++j)ranks[r++]=pool;
            for(int j=0;j<ns;++j){
                int a=last[j];
                if(q>>a&1)ranks[r++]=1<<a;
                else {gaps[k]=r;letters[k++]=a;}
            }
            for(int i=0;i<k;++i){
                int x=gaps[i]+1,can=0;
                for(int s:{E+1,E+2}){
                    int y=s-x;
                    if(y>=1&&y<=E&&y!=x)can|=ranks[y-1-(y>x)];
                }
                if(!(can&~adj[letters[i]]))return false;
            }
        }
        return true;
    }
    int solve(int p,U key,int depth){
        if(!budget)return -1;
        --budget;
        if((++work&262143)==0)tick();
        if(depth<3){
            auto it=memo.find(key);if(it!=memo.end())return it->second;
        }
        if(!necessary(p))return 0;
        if(p+ns==N){
            for(int j=0;j<ns;++j)if(!append(p+j,last[j]))return 0;
            return 1;
        }
        // Try common remaining types first; the sign of a timeout never prunes.
        int order[5];
        for(int a=0;a<K;++a){
            int j=a;
            while(j&&rem[a]>rem[order[j-1]]){order[j]=order[j-1];--j;}
            order[j]=a;
        }
        for(int j=0;j<K;++j){
            int a=order[j];
            if(!rem[a]||!append(p,a))continue;
            --rem[a];int v=solve(p+1,key*K+a,depth+1);++rem[a];
            if(v){
                if(v==1&&depth<3&&memo.size()<400000)memo[key]=true;
                return v;
            }
        }
        if(depth<3&&memo.size()<400000)memo[key]=false;
        return 0;
    }
    bool test(U key){
        auto it=memo.find(key);if(it!=memo.end())return it->second;
        ++queries;
        int rev[45],p=0;
        for(U z=key;z!=1;z/=K)rev[p++]=z%K;
        copy(tot,tot+K,rem);
        for(int j=0;j<ns;++j)--rem[last[j]];
        for(int j=0;j<p;++j){
            int a=rev[p-1-j];--rem[a];
            if(!append(j,a)){if(memo.size()<400000)memo[key]=false;return false;}
        }
        budget=limit;
        int v=solve(p,key,0);
        if(v<0)++uncertain;
        else if(memo.size()<400000)memo[key]=v;
        return v!=0;
    }
};
struct Win{Local d;A map;};
vector<Win> win;
struct Global{
    int row[48][48]{},w[48]{},b,c;
    bool append(int p,int a,int& mx){
        int col=1;
        for(int i=p-1;i>=0;--i){
            row[p+1][i]=row[p][i];
            if(!(nb[a]>>w[i]&1))continue;
            int l=1+col,r=1+max(1,row[p][i]);
            mx=max(mx,l);if(l>=E)return false;
            row[p+1][i]=max(row[p][i],l);col=max(col,r);
        }
        row[p+1][p]=0;w[p]=a;return true;
    }
    void dfs(int p,int id,A &rem,array<U,15> keys,int mx){
        if((++globalnodes&8191)==0)tick();
        if(p==n-2){
            ++leaves;
            if(append(p,b,mx)&&append(p+1,c,mx)){
                for(int i=0;i<n;++i)hit+=char('0'+w[i]);
                cout<<"HIT "<<hit<<" maximum left AP "<<mx<<endl;
            }
            return;
        }
        for(int a=0;a<8;++a)if(rem[a]&&pass[id+dx[a]]){
            int best=mx;if(!append(p,a,best))continue;
            auto next=keys;bool ok=true;
            for(int h=0;h<int(win.size());++h){
                int x=win[h].map[a];if(x<0)continue;
                next[h]=keys[h]*win[h].d.K+x;
                if(!win[h].d.test(next[h])){ok=false;break;}
            }
            if(!ok)continue;
            --rem[a];dfs(p+1,id+dx[a],rem,next,best);++rem[a];
            if(!hit.empty())return;
        }
    }
};
void run(int parameter,int seconds){
    m=parameter;n=5*m+3;E=2*m+2;
    S=1;win.clear();globalnodes=queries=work=uncertain=closed=leaves=0;
    deadline=C::now()+chrono::seconds(seconds);
    for(int a=0;a<8;++a){mult[a]=(a==0||a==3||a==6)?1:m;dx[a]=S;S*=1+mult[a];}
    pass.assign(S,0);
    // Only the elementary cut-rectangle capacity bound. An a x b
    // rectangle with no AP_(2m+2) has at most m(a+b-m) blue entries
    // when a,b>m, by m alternating pairs of first-column/last-row removals.
    for(int id=0;id<S;++id){
        A x,y;
        for(int a=0;a<8;++a){x[a]=id/dx[a]%(mult[a]+1);y[a]=mult[a]-x[a];}
        if(x[6]>x[0])continue;
        int sz[256]={};bool ok=true;
        for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
        for(int u=1;u<256&&ok;++u)if(sz[u]>m){
            int s=0;for(int b=0;b<8;++b)s+=y[b]*max(0,sz[u&nb[b]]-m);
            if(s>m*(sz[u]-m))ok=false;
        }
        pass[id]=ok;
    }
    for(int t:{0,3,7,4,1,2,5,6}){
        A h;h.fill(-1);vector<int> tot(3);
        for(int j=0;j<4;++j){
            int a=(t+j)%8;h[a]=j==0?0:j==3?1:2;tot[h[a]]+=mult[a];
        }
        win.push_back({Local(tot,true),h});win.back().d.limit=2500;
    }
    for(int t:{0,2,3,7,4,6,5}){
        A h;h.fill(-1);vector<int> tot(5);
        for(int j=0;j<5;++j){int a=(t+j)%8;h[a]=j;tot[j]=mult[a];}
        win.push_back({Local(tot,false),h});win.back().d.limit=1200;
    }
    Global g;
    try{
        for(int c:{6,3,1,2,4,5,7}){
            for(int b=0;b<8;++b){
                if(c==b&&mult[c]<2)continue;
                int id=S-1-dx[c];
                if(!pass[id]||!pass[id-dx[b]]){++closed;continue;}
                bool ok=true;
                for(auto &u:win){
                    vector<int>s;for(int a:{b,c})if(u.map[a]>=0)s.push_back(u.map[a]);
                    u.d.suffix(s);
                    if(!u.d.test(1)){ok=false;break;}
                }
                if(ok){
                    A rem;copy(mult,mult+8,rem.begin());--rem[b];--rem[c];
                    array<U,15> keys;keys.fill(1);
                    g.b=b;g.c=c;g.dfs(0,0,rem,keys,1);
                }
                if(hit.size())return;
                ++closed;
            }
            cout<<"m "<<m<<" finished last "<<c<<" closed suffix pairs "<<closed
                <<" visits "<<globalnodes<<" oracle work "<<work<<endl;
        }
        cout<<"m "<<m<<" EXCLUDED";
    }catch(const runtime_error& e){cout<<"m "<<m<<" INCOMPLETE "<<e.what();}
    cout<<" closed "<<closed<<" visits "<<globalnodes<<" leaves "<<leaves<<" queries "<<queries
        <<" oracle work "<<work<<" inconclusive (allowed) "<<uncertain<<endl;
}
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b){
        int d=(a-b+8)%8;if(d<3||d>5)nb[a]|=1<<b;
    }
    run(6,22);if(hit.empty())run(8,247);
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"lazy")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
