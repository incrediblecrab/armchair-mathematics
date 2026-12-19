```python
import os, shutil, subprocess, tempfile
from math import comb
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <queue>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Z=int64_t;
using S=pair<U,U>;
int pc(U x){return __builtin_popcountll(x);}
int idx(U x){return __builtin_ctzll(x);}
struct Hash{size_t operator()(S s)const{
 U z=s.first+0x9e3779b97f4a7c15ULL; z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
 return (z^(z>>27))*0x94d049bb133111ebULL ^ s.second;
}};
struct Edge{int v,rev; Z c;};
struct Flow{
 vector<vector<Edge>> g; vector<int> lev,it;
 Flow(int n):g(n),lev(n),it(n){}
 void add(int u,int v,Z c){int a=g[u].size(),b=g[v].size();g[u].push_back({v,b,c});g[v].push_back({u,a,0});}
 bool bfs(int s,int t){fill(lev.begin(),lev.end(),-1);queue<int> q;q.push(s);lev[s]=0;
 while(!q.empty()){int u=q.front();q.pop();for(auto &e:g[u])if(e.c&&lev[e.v]<0)lev[e.v]=lev[u]+1,q.push(e.v);}return lev[t]>=0;}
 Z dfs(int u,int t,Z f){if(u==t)return f;for(int &i=it[u];i<(int)g[u].size();++i){auto &e=g[u][i];if(e.c&&lev[e.v]==lev[u]+1){
 Z z=dfs(e.v,t,min(f,e.c));if(z){e.c-=z;g[e.v][e.rev].c+=z;return z;}}}return 0;}
};
struct Search{
 int k,d,N,m,seconds;U full,pref=0,adj[64]{};
 Z w[2][64]{},tab[2][8][256]{},target,total0=0,best=0;
 vector<vector<S>> groups;
 vector<tuple<U,U,int>> swaps;
 unordered_set<S,Hash> seen;
 S sol{0,0};long long nodes=0,cuts=0;bool timeout=false;
 chrono::steady_clock::time_point start;
 Search(int K,int D,int sec):k(K),d(D),N(1<<K),m(2*D+3-K),seconds(sec){
 full=N==64?~U(0):(U(1)<<N)-1;cin>>target;
 for(int i=0;i<N;i++){for(int b=0;b<2;b++)cin>>w[b][i];if(w[1][i]>w[0][i])pref|=U(1)<<i;
 total0+=w[0][i];adj[i]=U(1)<<i;for(int j=0;j<k;j++)if(!(i>>j&1))adj[i]|=U(1)<<(i|(1<<j));}
 for(int b=0;b<2;b++)for(int j=0;j<N/8;j++)for(int t=1;t<256;t++)tab[b][j][t]=tab[b][j][t&(t-1)]+w[b][8*j+idx(t)];
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
 U a=0,c=0;for(int v=0;v<N;v++){if((v>>i&1)&&!(v>>j&1))a|=U(1)<<v;if((v>>j&1)&&!(v>>i&1))c|=U(1)<<v;}
 swaps.emplace_back(a,c,(1<<j)-(1<<i));}
 for(int p=0;p<=k;p++)for(int P=0;P<N;P++)if(pc(P)==p){
 vector<S> raw;int q=d+1-p;
 for(int R=P;;R=(R-1)&P){for(int t=0;t<=q;t++){
 U z[2]={};for(int i=0;i<N;i++)if((i&P)==R)for(int b=0;b<2;b++){
 int a=d+1+b-pc(i);if(t<=a&&a<=m-q+t)z[b]|=U(1)<<i;}
 raw.emplace_back(z[0],z[1]);}if(!R)break;}groups.push_back(minimal(raw));}
 }
 vector<S> minimal(vector<S> v){sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
 sort(v.begin(),v.end(),[](S a,S b){return pc(a.first)+pc(a.second)<pc(b.first)+pc(b.second);});
 vector<S> out;for(auto a:v){bool ok=true;for(auto b:out)if(!(b.first&~a.first)&&!(b.second&~a.second)){ok=false;break;}if(ok)out.push_back(a);}return out;}
 Z sum(U x,int b){Z v=0;for(int j=0;x;j++,x>>=8)v+=tab[b][j][x&255];return v;}
 Z ub(U l,U h){return sum(l&~(h&pref),0)+sum(h&~(l&~pref),1);}
 U rev(U x){x=__builtin_bswap64(x);x=((x&0x5555555555555555ULL)<<1)|((x>>1)&0x5555555555555555ULL);
 x=((x&0x3333333333333333ULL)<<2)|((x>>2)&0x3333333333333333ULL);x=((x&0x0f0f0f0f0f0f0f0fULL)<<4)|((x>>4)&0x0f0f0f0f0f0f0f0fULL);return x>>(64-N);}
 S canon(S s){bool change=true;while(change){change=false;for(auto [a,b,t]:swaps){
 auto f=[&](U x){return (x&~(a|b))|((x&a)<<t)|((x&b)>>t);};
 S z={f(s.first),f(s.second)};if(z>s)s=z,change=true;}
 S z={rev(s.second),rev(s.first)};if(z>s)s=z,change=true;}return s;}
 S independent(U l,U h){cuts++;int s=2*N,t=s+1;Flow f(2*N+2);
 for(U x=l;x;x&=x-1){int i=idx(x);f.add(s,i,w[0][i]);for(U y=adj[i]&h;y;y&=y-1)f.add(i,N+idx(y),total0+1);}
 for(U x=h;x;x&=x-1){int i=idx(x);f.add(N+i,t,w[1][i]);}
 while(f.bfs(s,t)){fill(f.it.begin(),f.it.end(),0);while(f.dfs(s,t,total0+1)){}}
 U L=0,H=0;for(int i=0;i<N;i++){if(f.lev[i]>=0)L|=U(1)<<i;if(f.lev[N+i]<0)H|=U(1)<<i;}return {L&l,H&h};}
 void search(U l,U h){
 if(timeout)return;if((++nodes%128)==0&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds){timeout=true;return;}
 if(ub(l,h)<=best)return;auto ca=canon({l,h});l=ca.first;h=ca.second;
 if(seen.size()<1600000&&!seen.insert(ca).second)return;
 auto [L,H]=independent(l,h);Z opt=sum(L,0)+sum(H,1);if(opt<=best)return;
 vector<pair<Z,S>> chosen;int few=999;Z minmax=INT64_MAX;bool valid=true;
 for(auto &g:groups){bool miss=false;for(auto [a,b]:g)if(!(L&a)&&!(H&b)){miss=true;break;}
 if(miss)continue;valid=false;
 vector<S> raw;for(auto [a,b]:g)raw.emplace_back(a&l,b&h);
 auto small=minimal(raw);vector<pair<Z,S>> children;Z mx=0;
 for(auto [a,b]:small){U u=l&~a,v=h&~b;Z bound=ub(u,v);if(bound>best){children.push_back({bound,{u,v}});mx=max(mx,bound);}}
 if(children.empty())return;
 if((int)children.size()<few||((int)children.size()==few&&mx<minmax)){few=children.size();minmax=mx;chosen.swap(children);
 if(few==1)break;}}
 if(valid){best=opt;sol={L,H};return;}
 sort(chosen.rbegin(),chosen.rend());for(auto [b,z]:chosen)if(b>best)search(z.first,z.second);
 }
 void run(){start=chrono::steady_clock::now();
 U star=0;for(int i=0;i<N;i++)if(i&1)star|=U(1)<<i;best=sum(star,0);sol={star,0};
 search(full,full);cout<<"k,d "<<k<<" "<<d<<" "<<(timeout?"INCOMPLETE":"OPTIMAL")<<" size "<<best<<" target "<<target
 <<" low/high masks "<<sol.first<<" "<<sol.second<<" nodes "<<nodes<<" cuts "<<cuts<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
 if(best>target){for(int P=0;P<N;P++){bool found=false;int q=d+1-pc(P);
 for(int R=P;;R=(R-1)&P){for(int t=0;t<=q;t++){bool ok=true;for(int i=0;i<N;i++)if((i&P)==R)for(int b=0;b<2;b++)if(((b?sol.second:sol.first)>>i)&1){
 int a=d+1+b-pc(i);if(t<=a&&a<=m-q+t)ok=false;}if(ok){cout<<P<<":"<<R<<","<<t<<" ";found=true;break;}}
 if(found||!R)break;}if(!found)abort();}cout<<endl;}
 }
};
int main(){int k,d,sec;while(cin>>k>>d>>sec){Search s(k,d,sec);s.run();}}
'''
wd = Path(tempfile.mkdtemp(prefix="sperner_tag_opt_"))
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    (wd/"search.cpp").write_text("#include <tuple>\n"+src)
    subprocess.run([cc,"-std=c++17","-O3",str(wd/"search.cpp"),"-o",str(wd/"search")],check=True)
    jobs = [(5,d,7) for d in range(6,17)] + [(6,d,46) for d in (6,7,11,30)]
    def line(k,d,s):
        m=2*d+3-k
        return " ".join(map(str,[k,d,s,comb(2*d+3,d)]+
            [comb(m,d+1+b-i.bit_count()) for i in range(1<<k) for b in (0,1)]))
    print("solver path",str(wd/"search"),flush=True)
    subprocess.run([str(wd/"search")],input="\n".join(line(*j) for j in jobs)+"\n",text=True,check=True)
else:
    print("No C++ compiler available")
```
