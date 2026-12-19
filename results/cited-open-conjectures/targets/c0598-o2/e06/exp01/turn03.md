```python
import itertools, subprocess, tempfile
from pathlib import Path
import networkx as nx

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def p6(g):
    def go(i, s, k):
        a = g[i] & s
        return bool(a) if k == 1 else any(go(j, s & ~g[i], k-1) for j in bits(a))
    return any(go(i, ((1 << len(g))-1) ^ (1 << i), 5) for i in range(len(g)))

def canon(g):
    def rec(p):
        while True:
            q = []
            for t in p:
                groups = {}
                for i in bits(t):
                    key = tuple((g[i] & s).bit_count() for s in p)
                    groups[key] = groups.get(key, 0) | 1 << i
                q.extend(groups[k] for k in sorted(groups))
            if len(q) == len(p):
                break
            p = q
        if len(p) == len(g):
            order = [t.bit_length()-1 for t in p]
            return tuple(sum(((g[i] >> j) & 1) << h for h,j in enumerate(order)) for i in order)
        _, h = min((t.bit_count(), j) for j,t in enumerate(p) if t & (t-1))
        t = p[h]
        previous, keys = [], []
        for i in bits(t):
            if any(not ((g[i]^g[j]) & ~((1 << i)|(1 << j))) for j in previous):
                continue
            previous.append(i)
            keys.append(rec(p[:h]+[1 << i,t ^ (1 << i)]+p[h+1:]))
        return min(keys)
    return rec([(1 << len(g))-1])

def hard(g):
    left = (1 << len(g))-1
    while left:
        s = left & -left
        while True:
            a = s
            for i in bits(s):
                a |= g[i]
            if a == s:
                break
            s = a
        left &= ~s
        while s & (s-1):
            for i in bits(s):
                if any(not ((g[i]|1 << i) & s & ~(g[j]|1 << j)) for j in bits(g[i]&s)):
                    s ^= 1 << i
                    break
            else:
                return True
    return False

parent = [tuple(sum(1 << j for j in G[i]) for i in range(7))
          for G in nx.graph_atlas_g() if len(G)==7]
parent = [g for g in parent if not p6(g)]
seeds = {7:[g for g in parent if hard(g)]}
for n in (8,9,10):
    d = 13-n
    child = {}
    for g in parent:
        deg = [a.bit_count() for a in g]
        if max(deg)>d:
            continue
        eligible = sum(1 << i for i,v in enumerate(deg) if v<d)
        m = eligible
        while True:
            k = m.bit_count()
            if k<=d and all(v+((m>>i)&1)>=k for i,v in enumerate(deg)):
                h = tuple(a|(((m>>i)&1)<<(n-1)) for i,a in enumerate(g))+(m,)
                if not p6(h):
                    child.setdefault(canon(h),h)
            if not m:
                break
            m = (m-1)&eligible
    parent = list(child.values())
    seeds[n] = [g for g in parent if hard(g)]
assert [len(seeds[n]) for n in (7,8,9,10)] == [485,4762,3471,526]

src = r'''
#include <algorithm>
#include <cassert>
#include <chrono>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U s){return __builtin_popcount(s);}
int id(U b){return __builtin_ctz(b);}
U B(int i){return 1u<<i;}
#define EACH(i,s) for(U T##i=(s),i;T##i && ((i=id(T##i)),true);T##i&=T##i-1)
struct G {
    U a[15]={};int n=0;
    void add(U x){a[n]=x;EACH(i,x)a[i]|=B(n);++n;}
    U comp(U left)const{
        U b=left&-left,s=b;
        while(b){U t=0;EACH(i,b)t|=a[i];b=t&left&~s;s|=b;}
        return s;
    }
    bool path(int i,U s,int k)const{
        U t=s&a[i]; if(k==1)return t;
        EACH(j,t)if(path(j,s&~a[i],k-1))return true;
        return false;
    }
    bool p6()const{
        for(int i=n-1;i>=0;i--)if(path(i,(B(n)-1)^B(i),5))return true;
        return false;
    }
    bool fold()const{
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
          if(i!=j && !(a[i]&~(a[j]|B(j))))return true;
        return false;
    }
};
bool two(const G&g){
    const U full=B(g.n)-1;
    U dil[16384]={},s[14][14],t[14][14],q[14][14];
    for(U x=1;x<=full;x++){U b=x&-x;dil[x]=dil[x^b]|g.a[id(b)]|b;}
    for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++)
        if(!(s[i][j]=full&~(dil[B(i)]|dil[B(j)])))return true;
    while(true){
        for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++)t[i][j]=dil[s[i][j]];
        for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++){
            U x=t[i][j];EACH(k,g.a[i])x&=t[k][j];q[i][j]=x;
        }
        bool ch=false;
        for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++){
            U x=s[i][j]&q[i][j];EACH(k,g.a[j])x&=q[i][k];
            if(!x)return true;ch|=(s[i][j]!=x);s[i][j]=x;
        }
        if(!ch)return false;
    }
}
string canon(const G&g,vector<U> p){
    while(true){
        vector<U> q;
        for(U t:p){
            map<vector<int>,U> m;
            EACH(i,t){vector<int> v;for(U s:p)v.push_back(pc(g.a[i]&s));m[v]|=B(i);}
            for(auto&e:m)q.push_back(e.second);
        }
        if(q.size()==p.size())break;p.swap(q);
    }
    if(int(p.size())==g.n){
        string s;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++)
            s+=char('0'+!!(g.a[id(p[j])]&p[i]));return s;
    }
    int h=-1;
    for(int i=0;i<(int)p.size();i++)if(pc(p[i])>1 && (h<0||pc(p[i])<pc(p[h])))h=i;
    string best;U seen=0;
    EACH(i,p[h]){
        bool twin=false;EACH(j,seen)if(!((g.a[i]^g.a[j])&~(B(i)|B(j))))twin=true;
        if(twin)continue;seen|=B(i);
        auto q=p;q[h]^=B(i);q.insert(q.begin()+h,B(i));auto z=canon(g,q);
        if(best.empty()||z<best)best=z;
    }
    return best;
}
struct Root{
    int f,d;G base;U full,dil[1024]={};vector<U> comps,hard,m,h;
    Root(G F):f(F.n),d(13-f),base(F),full(B(f)-1){
        for(U x=1;x<=full;x++){U b=x&-x;dil[x]=dil[x^b]|F.a[id(b)]|b;}
        for(U l=full;l;){U c=F.comp(l);comps.push_back(c);l^=c;if(!win(F,c))hard.push_back(c);}
        assert(!hard.empty());base.add(0);
    }
    bool win(const G&g,U R)const{
        U s[15],t[15];
        for(int i=0;i<g.n;i++)if(!(s[i]=R&~(g.a[i]|B(i))))return true;
        while(true){
            for(int i=0;i<g.n;i++)t[i]=dil[s[i]];
            bool ch=false;
            for(int i=0;i<g.n;i++){
                U x=s[i]&t[i];EACH(j,g.a[i])x&=t[j];
                if(!x)return true;ch|=x!=s[i];s[i]=x;
            }
            if(!ch)return false;
        }
    }
    U survives(const G&g,U prior)const{
        U s=0;EACH(i,prior)if(!win(g,hard[i]))s|=B(i);return s;
    }
    bool masks(){
        U eligible=0;
        for(int i=0;i<f;i++){if(!base.a[i])return false;if(pc(base.a[i])<d)eligible|=B(i);}
        for(U x=1;x<=full;x++)if(!(x&~eligible)&&pc(x)<d){
            G g=base;g.add(x|B(f));if(g.p6())continue;
            U s=survives(g,B(hard.size())-1);if(s){m.push_back(x);h.push_back(s);}
        }
        return !m.empty();
    }
    bool possible(const G&g,const vector<int>& opts)const{
        U cover=0;
        for(int k:opts)cover|=m[k];
        for(U c:comps){
            bool attached=false;EACH(i,c)if(g.a[i]&~full)attached=true;
            if(!attached && !(cover&c))return false;
        }
        for(int i=0;i<f;i++)for(int j=0;j<f;j++)if(i!=j&&!(g.a[i]&~(g.a[j]|B(j)))){
            bool ok=false;for(int k:opts)if((m[k]&B(i))&&!(m[k]&B(j))){ok=true;break;}
            if(!ok)return false;
        }
        return true;
    }
};
long long nodes,leaves,foldfree,hardraw;set<string> uniq;
auto now(){return chrono::steady_clock::now();}
chrono::steady_clock::time_point deadline;
struct Timeout{};
void search(const Root&r,G g,int low,U prior){
    if(((++nodes)&8191)==0 && now()>deadline)throw Timeout();
    if(g.n==14){
        ++leaves;if(g.comp(B(14)-1)!=B(14)-1||g.fold())return;
        ++foldfree;if(two(g))return;++hardraw;uniq.insert(canon(g,{B(14)-1}));return;
    }
    U avail=0;for(int i=0;i<g.n;i++)if(pc(g.a[i])<r.d)avail|=B(i);
    vector<int> opts;
    for(int k=low;k<(int)r.m.size();k++)if(!(r.m[k]&~avail)&&(r.h[k]&prior))opts.push_back(k);
    if(opts.empty()||!r.possible(g,opts))return;
    for(int k:opts){
        U x=r.m[k],allowed=avail&~(B(r.f+1)-1);
        for(U y=allowed;;y=(y-1)&allowed){
            if(pc(x)+pc(y)<r.d){
                G z=g;z.add(x|B(r.f)|y);
                if(!z.p6()){
                    U next=r.survives(z,prior&r.h[k]);
                    if(next)search(r,z,k,next);
                }
            }
            if(!y)break;
        }
    }
}
int main(){
    vector<G> lists[11];int f;
    while(cin>>f){G g;g.n=f;for(int i=0;i<f;i++)cin>>g.a[i];lists[f].push_back(g);}
    for(int f:{10,9,8,7}){
        vector<Root> good;int singles=0,masks=0,maxm=0;
        for(G F:lists[f]){
            Root r(F);if(!r.masks())continue;++singles;
            vector<int> opts;for(int i=0;i<(int)r.m.size();i++)opts.push_back(i);
            if(!r.possible(r.base,opts))continue;
            masks+=r.m.size();maxm=max(maxm,int(r.m.size()));good.push_back(std::move(r));
        }
        cout<<"d="<<13-f<<" seeds="<<lists[f].size()<<" singles="<<singles
            <<" after_fold_and_component_feasibility="<<good.size()<<" masks="<<masks<<" max="<<maxm<<endl;
        nodes=leaves=foldfree=hardraw=0;uniq.clear();int done=0;
        deadline=now()+chrono::seconds(f==10?12:f==9?45:f==8?70:90);
        try{
            for(auto &r:good){search(r,r.base,0,B(r.hard.size())-1);++done;if(now()>deadline)throw Timeout();}
        }catch(Timeout&){}
        cout<<"d="<<13-f<<" seeds_completed="<<done<<"/"<<good.size()<<" nodes="<<nodes
            <<" guard_surviving_leaves="<<leaves<<" connected_foldfree="<<foldfree
            <<" two_cop_evasion_raw="<<hardraw<<" nonisomorphic_H="<<uniq.size()<<endl;
        if(!uniq.empty())cout<<"example_upper_triangle_by_columns="<<*uniq.begin()<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="core14-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"a.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","a.cpp","-o","go"],cwd=w,check=True)
    data = "".join(f"{n} "+" ".join(map(str,g))+"\n" for n,L in seeds.items() for g in L)
    subprocess.run([str(w/"go")],input=data,text=True,cwd=w,check=True,timeout=265)
```
