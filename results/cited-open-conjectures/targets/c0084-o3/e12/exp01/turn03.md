```python
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess, time

E = (1, 1, 1, 1)
def step(p, s):
    a,b,c,d = p
    if s == 0: return -a,b+2*a,c,d
    if s == 1: return a+b,-b,c+b,d+b
    if s == 2: return a,b+2*c,-c,d
    return a,b+2*d,c,-d

@lru_cache(None)
def val(w):
    return step(val(w[:-1]),w[-1]) if w else E

@lru_cache(None)
def lifts(p):
    if p == E: return {E:b""}
    out = {}
    for s in range(3):
        if p[s] < 0:
            for u,r in lifts(step(p,s)).items():
                for t in ((2,3) if s==2 else (s,)):
                    assert u[t]>0
                    out.setdefault(step(u,t),r+bytes([t]))
    return out

def near(w):
    words = {E:b""}
    for s in w:
        words.update({step(p,s):r+bytes([s]) for p,r in words.items() if p[s]>0})
    up = {p:[] for p in words}
    for p,r in words.items():
        for i in range(len(r)): up[val(r[:i]+r[i+1:])].append(p)
    q = {p:len(r)+len(up[p])-len(w) for p,r in words.items()}
    above = set()
    for p in sorted(words,key=lambda p:-len(words[p])):
        covers = [u for u in up[p] if len(words[u])==len(words[p])+1]
        if any(q[u] or u in above for u in covers): above.add(p)
    return [p for p in above if not q[p] and
            not any(q[u] and len(words[u])==len(words[p])+1 for u in up[p])]

def text(w): return "".join("abcd"[s] for s in w)
rows = []
for k in range(2,7):
    for f,(block,end) in enumerate([("babc","bab"),("bcba","bcb")]):
        w = bytes("abcd".index(c) for c in block*k+end)
        for tag,ws in [
            ("B",{r for p in near(w) for r in lifts(p).values()}),
            ("H",{r for r in lifts(val(w)).values() if 2 in r and 3 in r})]:
            for r in sorted(ws): rows.append(f"{k} {f} {tag} {text(r)}")
assert sum(" H " in r for r in rows)==352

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
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using ll=long long;
using P=array<int64_t,4>;
const P E{1,1,1,1};
struct Hash{size_t operator()(const P& p)const{
    uint64_t h=0x9e3779b97f4a7c15ULL;
    for(auto u:p)h^=uint64_t(u)+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);
    return h;
}};
P step(P p,int s){auto a=p[s];p[s]=-a;if(s==1){p[0]+=a;p[2]+=a;p[3]+=a;}else p[1]+=2*a;return p;}
P eval(const string& w){P p=E;for(char c:w)p=step(p,c-'a');return p;}
struct V{P p;array<int,4> nx{{-1,-1,-1,-1}};int prev=-1,s=-1,l=0,stamp=0,o=0,nc=0;};
vector<V> g;unordered_map<P,int,Hash> ids;vector<int> ed,loc;
int epoch=0;
int mul(int x,int s,bool build=false){
    int y=g[x].nx[s];if(y>=0)return y;
    P u=step(g[x].p,s);auto it=ids.find(u);
    if(it!=ids.end())y=it->second;
    else{
        assert(build && g[x].p[s]>0);y=g.size();
        V n;n.p=u;n.prev=x;n.s=s;n.l=g[x].l+1;g.push_back(n);ids.emplace(u,y);
    }
    g[x].nx[s]=y;g[y].nx[s]=x;return y;
}
string word(int x){string w;for(;x;x=g[x].prev)w.push_back('a'+g[x].s);reverse(w.begin(),w.end());return w;}
string show(int x){auto w=word(x);return w.empty()?"e":w;}
struct Target{int x,c;vector<int> old;};
struct Parent{int h,f;vector<int>a;vector<Target> t;};
Parent interval(const string& w,int f){
    ++epoch;Parent h{0,f,{0},{}};g[0].stamp=epoch;
    for(char c:w){
        int s=c-'a',n=h.a.size();
        for(int i=0;i<n;++i){int x=h.a[i];if(g[x].p[s]<0)continue;
            int y=mul(x,s,true);if(g[y].stamp!=epoch){g[y].stamp=epoch;h.a.push_back(y);}
        }
        h.h=mul(h.h,s);
    }
    assert(g[h.h].l==(int)w.size());
    stable_sort(h.a.begin(),h.a.end(),[](int x,int y){return g[x].l>g[y].l;});
    assert(h.a[0]==h.h);return h;
}
void index_edges(){
    size_t m=0;for(auto&v:g)m+=v.l;assert(m<2000000000);ed.reserve(m);
    for(int y=0;y<(int)g.size();++y){
        V& v=g[y];v.o=ed.size();if(!v.l)continue;
        int a[32],p=v.prev;a[0]=p;assert(p<y && v.l<32);
        for(int i=1;i<v.l;++i)a[i]=mul(ed[g[p].o+i-1],v.s);
        v.nc=partition(a,a+v.l,[&](int x){return g[x].l+1==v.l;})-a;
        ed.insert(ed.end(),a,a+v.l);
    }
    loc.assign(g.size(),-1);
}
struct Stat{
    ll tops=0,orbits=0,pairs=0,pos=0,regular=0,rise[32]{};
    ll inc[5][2][6]{},cuts[5][2][6]{};
    // Distinct cuts in the union of both parent-near-miss classes (not a sum).
    ll anyNear[6]{};
};
struct S{int cnt=0,q=-1;unsigned char det=99,above=0;};
struct N{int o,l,nc,uph=0,qh=0;};
struct Local{
    Parent& h;vector<N> n;vector<int> e;vector<S> a;
    Local(Parent& H):h(H),n(H.a.size()),a(H.a.size()){
        size_t m=0;for(int x:H.a)m+=g[x].l;e.reserve(m);
        for(int i=0;i<(int)n.size();++i)loc[H.a[i]]=i;
        for(int i=0;i<(int)n.size();++i){
            auto&v=g[H.a[i]];n[i]={(int)e.size(),v.l,v.nc};
            for(int t=0;t<v.l;++t){int u=loc[ed[v.o+t]];assert(u>i);e.push_back(u);}
        }
    }
    ~Local(){for(int x:h.a)loc[x]=-1;}
    void cert(int W,int X){
        int L=n[W].l;vector<vector<int>> up(n.size());
        for(int y=0;y<(int)n.size();++y)if(a[y].q>=0){
            string r=word(h.a[y]);set<int> down;
            for(int i=0;i<(int)r.size();++i){
                int u=loc[ids.at(eval(r.substr(0,i)+r.substr(i+1)))];
                assert(u>=0 && a[u].q>=0);down.insert(u);up[u].push_back(y);
            }
            assert(down.size()==r.size());
        }
        auto degree=[&](int v){return n[v].l+(int)up[v].size();};
        for(int v=0;v<(int)n.size();++v)if(a[v].q>=0)assert(degree(v)==L+a[v].q);
        assert(degree(X)==L);
        cout<<"HIT H="<<show(h.h)<<" w="<<show(h.a[W])<<" x="<<show(h.a[X])<<" L="<<L<<" degree(x)="<<degree(X)<<" chain";
        int v=X;cout<<" "<<show(h.a[v]);
        while(degree(v)==L){int z=-1;for(int y:up[v])if(n[y].l==n[v].l+1 && (degree(y)>L || a[y].above)){z=y;break;}
            assert(z>=0);v=z;cout<<" "<<show(h.a[v]);}
        cout<<" degree(z)="<<degree(v)<<" all-up";
        for(int y:up[X]){assert(degree(y)==L);cout<<" "<<show(h.a[y])<<":"<<degree(y);}
        cout<<endl;exit(11);
    }
    void scan(int W,int j,int mult=1,Stat* st=nullptr){
        fill(a.begin(),a.end(),S{});int L=n[W].l;
        for(int y=W;y<(int)n.size();++y){
            S& b=a[y];if(y!=W && !b.cnt)continue;N& v=n[y];
            if(!j){v.uph=b.cnt;b.q=v.qh=v.l+b.cnt-L;}
            else{int lost=v.uph-b.cnt;assert(lost>=0);b.q=v.qh+j-lost;assert(b.q==v.l+b.cnt-L);}
            assert(b.q>=0);
            if(st){
                st->pairs+=mult;
                if(b.q)st->pos+=mult;
                else if(!b.above){assert(b.det==99);st->regular+=mult;}
                else if(b.det!=99)st->rise[b.det-v.l]+=mult;
            }
            if(b.q){
                for(int t=v.o;t<v.o+v.nc;++t){auto& z=a[e[t]];++z.cnt;z.det=v.l;z.above=1;}
                for(int t=v.o+v.nc;t<v.o+v.l;++t){auto& z=a[e[t]];++z.cnt;z.det=v.l;}
            }else{
                if(b.above)for(int t=v.o;t<v.o+v.nc;++t)a[e[t]].above=1;
                for(int t=v.o;t<v.o+v.l;++t)++a[e[t]].cnt;
            }
        }
        for(int x=W;x<(int)n.size();++x)if(!a[x].q && a[x].above && a[x].det==99)cert(W,x);
    }
};
struct Job{int w,m;};
int main(int argc,char** argv){
    assert(argc==3);int k=stoi(argv[2]);ifstream in(argv[1]);int kk,f;char tag;string w;
    V id;id.p=E;g.push_back(id);ids[E]=0;
    vector<Parent> hs;vector<string> bases[2];unordered_set<int> lift[2];
    while(in>>kk>>f>>tag>>w)if(kk==k){
        if(tag=='B')bases[f].push_back(w);else hs.push_back(interval(w,f));
    }
    for(int f=0;f<2;++f)for(auto& s:bases[f]){auto it=ids.find(eval(s));if(it!=ids.end())lift[f].insert(it->second);}
    index_edges();map<int,vector<int>> assoc[4];ll cls[5]{};
    for(int i=0;i<(int)hs.size();++i){
        auto& h=hs[i];Local G(h);G.scan(0,0);
        vector<int> target(h.a.size(),-1);
        for(int x=0;x<(int)h.a.size();++x){
            int v=h.a[x];auto& a=G.a[x];assert(a.q>=0);
            bool nm=!a.q && a.above && a.det>g[v].l+1;
            bool b=lift[h.f].count(v);if(!nm&&!b)continue;
            int c=nm?(b?0:1):a.q?2:!a.above?3:4;
            ++cls[c];target[x]=h.t.size();h.t.push_back({v,c,{}});
        }
        for(int y=0;y<(int)h.a.size();++y)if(G.a[y].q){
            N v=G.n[y];for(int t=v.o;t<v.o+v.l;++t){int a=target[G.e[t]];if(a>=0)h.t[a].old.push_back(h.a[y]);}
        }
        set<int> layer{h.h};
        for(int j=1;j<=3;++j){
            set<int> sub;
            for(int y:layer)sub.insert(ed.begin()+g[y].o,ed.begin()+g[y].o+g[y].nc);
            for(int y:sub)assoc[j][y].push_back(i);layer.swap(sub);
        }
    }
    cout<<"PARENT "<<k<<" "<<hs.size()<<" "<<g.size()<<" "<<ed.size()<<" classes";
    for(ll a:cls)cout<<" "<<a;cout<<endl;
    for(int j=1;j<=3;++j){
        // Reversal and c<->d preserve each folded parent and all base classes.
        // Count each actual w once, and each incident (H,w,x) with its own H.
        set<int> seen;vector<vector<Job>> jobs(hs.size());Stat st;
        for(auto& [y,owners]:assoc[j])if(!seen.count(y)){
            string r=word(y);set<int> orb;
            for(int sw=0;sw<2;++sw){
                orb.insert(ids.at(eval(r)));reverse(r.begin(),r.end());orb.insert(ids.at(eval(r)));
                reverse(r.begin(),r.end());for(char& c:r)if(c=='c')c='d';else if(c=='d')c='c';
            }
            for(int u:orb){assert(assoc[j].at(u).size()==owners.size());assert(seen.insert(u).second);}
            jobs[owners.front()].push_back({y,(int)orb.size()});
        }
        for(int i=0;i<(int)hs.size();++i)if(!jobs[i].empty()){
            Local G(hs[i]);G.scan(0,0);
            for(auto job:jobs[i]){
                int v=job.w,m=job.m;G.scan(loc[v],j,m,&st);++st.orbits;st.tops+=m;
                bool flag[5][2][6]{};
                for(int hi:assoc[j].at(v))for(auto& t:hs[hi].t){
                    int x=loc[t.x],out=0;
                    if(x>=0 && G.a[x].q>=0){
                        auto& a=G.a[x];
                        if(a.q)out=1;
                        else if(a.det==99)out=a.above?5:4;
                        else{
                            bool kept=false;
                            for(int u:t.old){int z=loc[u];if(z>=0 && G.a[z].q>0){kept=true;break;}}
                            out=kept?2:3;
                        }
                    }
                    int arm=!t.old.empty();flag[t.c][arm][out]=true;st.inc[t.c][arm][out]+=m;
                }
                for(int o=0;o<6;++o){
                    for(int c=0;c<5;++c)for(int arm=0;arm<2;++arm)if(flag[c][arm][o])st.cuts[c][arm][o]+=m;
                    if(flag[0][1][o]||flag[1][1][o])st.anyNear[o]+=m;
                }
            }
        }
        assert(st.tops==(ll)assoc[j].size());
        cout<<"SCAN "<<k<<" "<<j<<" "<<st.tops<<" "<<st.orbits<<" "<<st.pairs<<" "<<st.pos<<" "<<st.regular<<" rises";
        for(int r=1;r<32;++r)if(st.rise[r])cout<<" "<<r<<":"<<st.rise[r];cout<<"\n";
        // Per (class,has-old-detector): absent, base positive, old retained,
        // new detector only, regular above, failure. Same six fields for distinct cuts.
        for(int c=0;c<5;++c)for(int arm=0;arm<2;++arm){
            auto* I=st.inc[c][arm];if(!accumulate(I,I+6,0LL))continue;
            cout<<"T "<<k<<" "<<j<<" "<<c<<" "<<arm;for(int o=0;o<6;++o)cout<<" "<<I[o];
            cout<<" cuts";for(int o=0;o<6;++o)cout<<" "<<st.cuts[c][arm][o];cout<<"\n";
        }
        cout<<"UNION "<<k<<" "<<j;for(ll a:st.anyNear)cout<<" "<<a;cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="mixed-cutscan-") as tmp:
    p=Path(tmp)
    (p/"in").write_text("\n".join(rows)+"\n")
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    t0=time.monotonic()
    for k in range(2,7):
        result=subprocess.run([str(p/"s"),str(p/"in"),str(k)])
        print("elapsed",k,round(time.monotonic()-t0,2),"return",result.returncode,flush=True)
        if result.returncode: break
```
