```python
from functools import lru_cache
from pathlib import Path
import tempfile, subprocess

# Resolve the transfer counts on *new full-support cuts only*, now for every
# formerly detected base, not only the 14,252 near misses and the folded lifts.
E = (1,1,1,1)
def step(p,s):
    a,b,c,d=p
    if s==0:return -a,b+2*a,c,d
    if s==1:return a+b,-b,c+b,d+b
    if s==2:return a,b+2*c,-c,d
    return a,b+2*d,c,-d
def enc(w):return bytes("abcd".index(c) for c in w)
def txt(w):return "".join("abcd"[s] for s in w)
@lru_cache(maxsize=250000)
def val(w):return step(val(w[:-1]),w[-1]) if w else E
@lru_cache(None)
def lifts(p):
    if p==E:return {E:b""}
    out={}
    for s in range(3):
        if p[s]<0:
            for u,r in lifts(step(p,s)).items():
                for t in ((2,3) if s==2 else (s,)):
                    assert u[t]>0
                    out.setdefault(step(u,t),r+bytes([t]))
    return out
def graph(w):
    words={E:b""}
    for s in w:
        words.update({step(p,s):r+bytes([s]) for p,r in words.items() if p[s]>0})
    up={p:[] for p in words}
    for y,r in words.items():
        down={val(r[:i]+r[i+1:]) for i in range(len(r))}
        assert len(down)==len(r)
        for x in down:up[x].append(y)
    q={p:len(r)+len(up[p])-len(w) for p,r in words.items()}
    return words,up,q

# Direct interval certificate for the illustrative neutralization, not a hit.
x=val(enc("acbadbacba"))
for r in ["babcbabcbabdbabcbab","babcbabcabdbabcbab"]:
    w=enc(r);words,up,q=graph(w)
    reach={x}
    for p in sorted(words,key=lambda p:len(words[p])):
        if p in reach:
            reach.update(y for y in up[p] if len(words[y])==len(words[p])+1)
    from collections import Counter
    print("EXAMPLE",r,"[x,top] defect histogram",sorted(Counter(q[y] for y in reach).items()),
          "upward detector defects",[q[y] for y in up[x] if q[y]],flush=True)

rows=[];nf=0
for k in range(2,7):
    for f,(block,end) in enumerate([("babc","bab"),("bcba","bcb")]):
        w=enc(block*k+end)
        words,up,q=graph(w)
        near=[p for p in words if not q[p] and any(q[y] for y in up[p])
              and not any(q[y] and len(words[y])==len(words[p])+1 for y in up[p])]
        nf+=len(near)
        for tag,ws in [("B",{r for p in near for r in lifts(p).values()}),
                       ("H",{r for r in lifts(val(w)).values() if 2 in r and 3 in r})]:
            for r in sorted(ws):rows.append(f"{k} {f} {tag} {txt(r)}")
assert nf==36 and sum(" H " in r for r in rows)==352

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using P=array<int64_t,4>;using ll=long long;
const P id{1,1,1,1};
struct Hash{size_t operator()(const P& p)const{
    uint64_t h=0x9e3779b97f4a7c15ULL;
    for(auto u:p)h^=uint64_t(u)+0x9e3779b97f4a7c15ULL+(h<<6)+(h>>2);return h;
}};
P step(P p,int s){ll a=p[s];p[s]=-a;if(s==1){p[0]+=a;p[2]+=a;p[3]+=a;}else p[1]+=2*a;return p;}
P eval(const string& w){P p=id;for(char c:w)p=step(p,c-'a');return p;}
set<P> orb(string w){
    set<P> a;
    for(int sw=0;sw<2;++sw){
        a.insert(eval(w));reverse(w.begin(),w.end());a.insert(eval(w));
        reverse(w.begin(),w.end());for(char& c:w)if(c=='c')c='d';else if(c=='d')c='c';
    }
    return a;
}
struct Meta{int orbit=0,flags=0;};
map<P,Meta> cuts[4];
ll inc[4][6][2]{},pc[6]{},nh=0;
struct V{
    P p;array<int,4> nx{{-1,-1,-1,-1}};
    int prev=-1,s=-1,l=0,supp=0,o=0,idx=-1;
};
struct N{int l=0,o=0,nc=0,uph=0,qh=0,old=0,oldcover=0,cls=-1;};
struct State{int up=0;bool det=false,kept=false,above=false;};
void test(const string& H,int mult,const set<P>& lifted){
    nh+=mult;
    V first;first.p=id;vector<V> g{first};unordered_map<P,int,Hash> ids;ids[id]=0;
    for(char c:H){
        int n=g.size(),s=c-'a';
        for(int x=0;x<n;++x)if(g[x].p[s]>0 && g[x].nx[s]<0){
            P p=step(g[x].p,s);auto [it,fresh]=ids.emplace(p,g.size());int y=it->second;
            if(fresh){V v;v.p=p;v.prev=x;v.s=s;v.l=g[x].l+1;v.supp=g[x].supp|(1<<s);g.push_back(v);}
            g[x].nx[s]=y;g[y].nx[s]=x;
        }
    }
    int L=H.size(),n=g.size();
    vector<int> order(n),d; iota(order.begin(),order.end(),0);
    stable_sort(order.begin(),order.end(),[&](int a,int b){return g[a].l>g[b].l;});
    for(int i=0;i<n;++i)g[order[i]].idx=i;
    assert(g[order[0]].p==eval(H) && g[order[0]].l==L);
    size_t sz=0;for(auto& v:g)sz+=v.l;d.reserve(sz);
    for(int y=0;y<n;++y){
        V& v=g[y];v.o=d.size();if(!v.l)continue;
        V& p=g[v.prev];d.push_back(v.prev);
        for(int t=0;t<p.l;++t){
            int x=d[p.o+t],u=g[x].nx[v.s];
            if(u<0){u=ids.at(step(g[x].p,v.s));g[x].nx[v.s]=u;g[u].nx[v.s]=x;}
            d.push_back(u);
        }
    }
    vector<N> ns(n);vector<int> ed;ed.reserve(sz);
    for(int i=0;i<n;++i){
        V& v=g[order[i]];N& a=ns[i];a.l=v.l;a.o=ed.size();
        for(int t=v.o;t<v.o+v.l;++t){
            int x=g[d[t]].idx;assert(x>i);ed.push_back(x);++ns[x].uph;
        }
        a.nc=partition(ed.begin()+a.o,ed.end(),[&](int x){return g[order[x]].l+1==v.l;})-(ed.begin()+a.o);
    }
    for(int i=0;i<n;++i){
        N& a=ns[i];a.qh=a.l+a.uph-L;assert(a.qh>=0);
        if(a.qh)for(int t=0;t<a.l;++t){
            N& z=ns[ed[a.o+t]];z.old=1;if(t<a.nc)z.oldcover=1;
        }
        if(a.old){
            bool b=lifted.count(g[order[i]].p);
            a.cls=(a.qh?4:a.oldcover?2:0)+b;pc[a.cls]+=mult;
        }
    }
    auto word=[&](int i){
        string r;for(int u=order[i];u;u=g[u].prev)r.push_back('a'+g[u].s);
        reverse(r.begin(),r.end());return r;
    };
    vector<State> st(n);
    for(int W=1;W<n;++W){
        int j=L-ns[W].l;if(j>3)break;if(g[order[W]].supp!=15)continue;
        auto O=orb(word(W));auto& meta=cuts[j][*O.begin()];meta.orbit=O.size();
        fill(st.begin(),st.end(),State{});
        for(int i=W;i<n;++i){
            auto& a=st[i];if(i!=W && !a.up)continue;
            N& v=ns[i];int lost=v.uph-a.up,q=v.qh+j-lost;
            assert(lost>=0 && q>=0 && q==v.l+a.up-ns[W].l);
            if(!q){
                if(a.above!=a.det){
                    cout<<"DISCREPANCY "<<H<<" "<<word(W)<<" "<<word(i)<<endl;exit(1);
                }
                if(v.cls>=0 && !a.kept){
                    int outcome=a.det?0:1;inc[j][v.cls][outcome]+=mult;
                    meta.flags|=1<<(2*v.cls+outcome);
                }
            }
            if(q){
                for(int t=v.o;t<v.o+v.l;++t){
                    auto& z=st[ed[t]];++z.up;z.det=true;
                    if(v.qh)z.kept=true;if(t<v.o+v.nc)z.above=true;
                }
            }else{
                if(a.above)for(int t=v.o;t<v.o+v.nc;++t)st[ed[t]].above=true;
                for(int t=v.o;t<v.o+v.l;++t)++st[ed[t]].up;
            }
        }
    }
}
int main(){
    vector<string> hs[7][2];set<P> bs[7][2];int k,f;char tag;string w;
    while(cin>>k>>f>>tag>>w){if(tag=='H')hs[k][f].push_back(w);else bs[k][f].insert(eval(w));}
    for(k=2;k<=6;++k)for(f=0;f<=1;++f){
        set<P> seen,expected;
        for(auto& h:hs[k][f])expected.insert(eval(h));
        for(auto& h:hs[k][f])if(!seen.count(eval(h))){
            auto O=orb(h);for(auto p:O){assert(expected.count(p));seen.insert(p);}
            test(h,O.size(),bs[k][f]);
        }
        assert(seen==expected);
    }
    assert(nh==352 && pc[0]+pc[1]==14252 && pc[1]==96 && pc[5]==5760);
    cout<<"Parent classes";for(auto a:pc)cout<<" "<<a;cout<<"\n";
    for(int j=1;j<=3;++j){
        int nt=0;for(auto& [p,m]:cuts[j])nt+=m.orbit;
        assert(nt==(j==1?2956:j==2?11723:29735));
        cout<<"depth "<<j<<" full-support distinct tops "<<nt<<"\n";
        // Atom classes: parent-zero noncover-only (0,1), parent-zero detecting
        // cover (2,3), parent-positive with old detector (4,5); odd = lifted.
        // Each row: new-only incidences, regular-above incidences,
        // new-only distinct cuts, regular-above distinct cuts.
        for(auto [name,mask]:vector<pair<string,int>>{
            {"96",2},{"14252",3},{"old_zero",15},{"5760",32},{"lifted_cover",8},{"all_old",63}}){
            ll I[2]{},C[2]{};
            for(int out=0;out<2;++out){
                int b=0;
                for(int c=0;c<6;++c)if(mask&(1<<c)){b|=1<<(2*c+out);I[out]+=inc[j][c][out];}
                for(auto& [p,m]:cuts[j])if(m.flags&b)C[out]+=m.orbit;
            }
            cout<<name<<" "<<I[0]<<" "<<I[1]<<" "<<C[0]<<" "<<C[1]<<"\n";
        }
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp)
    (p/"t.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-march=native",str(p/"t.cpp"),"-o",str(p/"t")],check=True)
    subprocess.run([str(p/"t")],input="\n".join(rows)+"\n",text=True,check=True)
```
