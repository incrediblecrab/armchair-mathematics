```python
from pathlib import Path
import json, subprocess, time

work = Path("/tmp/lookup-cuts-rtcgs3gp")
families = json.loads((work/"families.json").read_text())
(work/"input").write_text("".join(
    f"{g['k']} {g['f']} {tag} {w}\n"
    for g in families for tag,key in [('B','bases'),('H','parents')]
    for w in g[key]))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int64_t,4>;
using ll=long long;
struct Hash {
    size_t operator()(const P& p) const {
        uint64_t h=0x9e3779b97f4a7c15ULL;
        for(auto a:p) h^=uint64_t(a)+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);
        return h;
    }
};
P step(P p,int s) {
    auto t=p[s]; p[s]=-t;
    if(s==1){p[0]+=t;p[2]+=t;p[3]+=t;}else p[1]+=2*t;
    return p;
}
struct Node {
    P p;
    array<int,4> next{{-1,-1,-1,-1}};
    int prev=-1,s=-1,len=0,support=0,gen=0;
};
vector<Node> g;
unordered_map<P,int,Hash> ids;
int generation=0;
int move_id(int x,int s,bool build) {
    int y=g[x].next[s];
    if(y>=0)return y;
    P u=step(g[x].p,s);
    auto it=ids.find(u);
    if(it!=ids.end())y=it->second;
    else {
        assert(build && g[x].p[s]>0);
        y=g.size(); Node n;
        n.p=u;n.prev=x;n.s=s;n.len=g[x].len+1;n.support=g[x].support|(1<<s);
        g.push_back(n);ids.emplace(u,y);
    }
    g[x].next[s]=y;g[y].next[s]=x;
    return y;
}
int add_interval(const string& w) {
    ++generation;
    vector<int> a{0};g[0].gen=generation;int top=0;
    for(char c:w){
        int s=c-'a',n=a.size();
        for(int i=0;i<n;++i){
            int x=a[i];if(g[x].p[s]<0)continue;
            int y=move_id(x,s,true);
            if(g[y].gen!=generation){a.push_back(y);g[y].gen=generation;}
        }
        top=move_id(top,s,false);
    }
    assert(g[top].len==(int)w.size());return top;
}
string word(int x){
    string w;for(;x;x=g[x].prev)w.push_back('a'+g[x].s);
    reverse(w.begin(),w.end());return w.empty()?"e":w;
}
vector<int> off,ce,edges;
vector<unsigned char> rk;
void edge_index(){
    int n=g.size();off.resize(n+1);ce.resize(n);rk.resize(n);
    size_t total=0;for(auto& t:g)total+=t.len;
    assert(total<2000000000);edges.reserve(total);
    for(int y=0;y<n;++y){
        int l=rk[y]=g[y].len;off[y]=edges.size();
        if(l){
            int p=g[y].prev,s=g[y].s;
            int a[40];a[0]=p;assert(l<40 && p<y);
            for(int i=1;i<l;++i)a[i]=move_id(edges[off[p]+i-1],s,false);
            int nc=partition(a,a+l,[&](int v){return g[v].len==l-1;})-a;
            ce[y]=off[y]+nc;edges.insert(edges.end(),a,a+l);
            for(int i=0;i<l;++i)assert(g[a[i]].len<l);
        }
    }
    off[n]=edges.size();
}
struct State {int stamp=0,cnt=0,q=0,det=99,above=0;};
vector<State> st;
vector<int> bucket[40],parentUp;
int epoch=0,L;
inline State& touch(int x){
    State& z=st[x];
    if(z.stamp!=epoch){
        z={epoch,0,0,99,0};
        bucket[rk[x]].push_back(x);
    }
    return z;
}
void scan(int top,int j=0){
    ++epoch;for(auto& v:bucket)v.clear();
    L=rk[top];touch(top);
    for(int l=L;l>=0;--l)for(int y:bucket[l]){
        State& b=st[y];
        if(j){
            // Every downward edge survives. cnt is the number of surviving upward edges.
            int lost=parentUp[y]-b.cnt;
            assert(lost>=0);
            b.q=(l+parentUp[y]-(L+j))+j-lost;
        }else b.q=l+b.cnt-L;
        assert(b.q>=0);
        int above=(b.q>0 || b.above);
        for(int i=off[y];i<ce[y];++i){
            State& a=touch(edges[i]);++a.cnt;a.above|=above;
            if(b.q)a.det=l;
        }
        for(int i=ce[y];i<off[y+1];++i){
            State& a=touch(edges[i]);++a.cnt;
            if(b.q)a.det=l;
        }
    }
}
bool linked(int x,int y,bool covers){
    auto first=edges.begin()+off[y],last=edges.begin()+(covers?ce[y]:off[y+1]);
    return find(first,last,x)!=last;
}
void witness(int h,int w,int x){
    cout<<"HIT H="<<word(h)<<" w="<<word(w)<<" x="<<word(x)<<" length(w)="<<L<<"\n";
    int v=x;cout<<"cover chain: "<<word(v);
    while(!st[v].q){
        int nxt=-1;
        for(int y:bucket[rk[v]+1])if((st[y].q||st[y].above)&&linked(v,y,true)){nxt=y;break;}
        assert(nxt>=0);v=nxt;cout<<" "<<word(v);
    }
    cout<<"\ndeg(z)="<<rk[v]+st[v].cnt<<" deg(x)="<<rk[x]+st[x].cnt<<"\nup:";
    for(int l=rk[x]+1;l<=L;++l)for(int y:bucket[l])if(linked(x,y,false))
        cout<<" "<<word(y)<<":"<<l+st[y].cnt;
    cout<<endl;exit(11);
}
struct Target {int x,cls;vector<int> old;};
struct Parent {int h,f;vector<Target> t;};
struct Stats {
    ll tops=0,pairs=0,pos=0,regular=0;
    array<ll,40> rise{};
    // H,w,x incidences and distinct w. arm=1 means at least one old detector.
    ll inc[5][2][6]{},distinct[5][2][6]{};
};
int main(int argc,char** argv){
    assert(argc==7);
    int k=stoi(argv[2]),j0=stoi(argv[3]),j1=stoi(argv[4]),
        shard=stoi(argv[5]),ns=stoi(argv[6]);
    auto start=chrono::steady_clock::now();
    P id{1,1,1,1};Node e;e.p=id;g.push_back(e);ids.emplace(id,0);
    vector<Parent> parents;vector<string> bases[2];unordered_set<int> lift[2];
    ifstream in(argv[1]);int kk,f;char tag;string w;
    while(in>>kk>>f>>tag>>w)if(kk==k){
        if(tag=='B')bases[f].push_back(w);
        else parents.push_back({add_interval(w),f,{}});
    }
    assert(!parents.empty());
    for(int f=0;f<2;++f)for(auto& w:bases[f]){
        P p=id;for(char c:w)p=step(p,c-'a');
        auto it=ids.find(p);if(it!=ids.end())lift[f].insert(it->second);
    }
    edge_index();st.resize(g.size());parentUp.resize(g.size());
    map<int,vector<int>> assoc[4];ll classes[5]{};
    for(int i=0;i<(int)parents.size();++i){
        Parent& h=parents[i];scan(h.h);
        unordered_map<int,int> target;
        for(auto& row:bucket)for(int x:row){
            auto& a=st[x];bool lifted=lift[h.f].count(x);
            bool nm=!a.q && a.above && a.det>rk[x]+1;
            if(!nm && !lifted)continue;
            if(nm)assert(a.det!=99);
            int c=nm?(lifted?0:1):a.q?2:!a.above?3:4;
            ++classes[c];target[x]=h.t.size();h.t.push_back({x,c,{}});
        }
        // Save old detectors of the selected bases, including all reflection rises.
        for(auto& row:bucket)for(int y:row)if(st[y].q)
            for(int t=off[y];t<off[y+1];++t){
                auto it=target.find(edges[t]);
                if(it!=target.end())h.t[it->second].old.push_back(y);
            }
        set<int> layer{h.h};
        for(int j=1;j<=j1;++j){
            set<int> next;
            for(int y:layer)next.insert(edges.begin()+off[y],edges.begin()+ce[y]);
            if(j>=j0)for(int v:next)if(g[v].support==15)assoc[j][v].push_back(i);
            layer.swap(next);
        }
    }
    cout<<"index k="<<k<<" vertices="<<g.size()<<" edges="<<edges.size()
        <<" parent_target_classes";for(auto c:classes)cout<<" "<<c;cout<<endl;
    for(int j=j0;j<=j1;++j){
        Stats s;vector<vector<int>> owned(parents.size());
        int seq=0;for(auto& [v,hs]:assoc[j]){if(seq++%ns==shard)owned[hs[0]].push_back(v);}
        for(int i=0;i<(int)parents.size();++i)if(owned[i].size()){
            int h=parents[i].h;scan(h);
            for(auto& row:bucket)for(int v:row)parentUp[v]=st[v].cnt;
            for(int v:owned[i]){
                scan(v,j);++s.tops;
                for(int l=0;l<=L;++l)for(int x:bucket[l]){
                    auto& a=st[x];++s.pairs;
                    if(a.q){++s.pos;continue;}
                    if(!a.above){assert(a.det==99);++s.regular;continue;}
                    if(a.det==99)witness(h,v,x);
                    ++s.rise[a.det-l];
                }
                bool flags[5][2][6]{};
                for(int hi:assoc[j].at(v))for(auto& t:parents[hi].t){
                    State& a=st[t.x];int out;
                    if(a.stamp!=epoch)out=0;
                    else if(a.q)out=1;
                    else {
                        bool retained=false;
                        if(a.det!=99)for(int y:t.old)if(st[y].stamp==epoch && st[y].q){retained=true;break;}
                        out=retained?2:a.det!=99?3:!a.above?4:5;
                    }
                    int arm=!t.old.empty();
                    ++s.inc[t.cls][arm][out];flags[t.cls][arm][out]=true;
                }
                for(int c=0;c<5;++c)for(int a=0;a<2;++a)for(int o=0;o<6;++o)
                    s.distinct[c][a][o]+=flags[c][a][o];
            }
        }
        cout<<"scan "<<k<<" "<<j<<" "<<shard<<"/"<<ns<<" "<<s.tops<<" "<<s.pairs
            <<" "<<s.pos<<" "<<s.regular<<" rises";
        for(int r=1;r<40;r+=2)if(s.rise[r])cout<<" "<<r<<":"<<s.rise[r];
        cout<<"\n";
        for(int c=0;c<5;++c)for(int a=0;a<2;++a){
            ll sum=0;for(ll n:s.inc[c][a])sum+=n;if(!sum)continue;
            cout<<"transfer "<<k<<" "<<j<<" "<<c<<" "<<a;
            for(ll n:s.inc[c][a])cout<<" "<<n;
            cout<<" cuts";for(ll n:s.distinct[c][a])cout<<" "<<n;
            cout<<"\n";
        }
        cout<<"seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''
(work/"search.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","-o",str(work/"search"),str(work/"search.cpp")],check=True)
for k in range(2,6):
    proc = subprocess.run([str(work/"search"),str(work/"input"),str(k),"1","3","0","1"],
                          stdout=subprocess.PIPE,text=True)
    (work/f"log-{k}").write_text(proc.stdout)
    print("\n".join(l for l in proc.stdout.splitlines()
                    if not l.startswith("transfer") or l.split()[3:5]==["0","1"]),flush=True)
    proc.check_returncode()
```
