```python
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

# Self-contained: the runner does not preserve the preceding turn's directory.
t0 = time.monotonic()
r = [0]
for n in range(1, 16):
    v = [1] + [0]*(n-1)
    for d in range(1, n):
        v = [sum(v[i-j*d]*comb(r[d]+j-1, j) for j in range(i//d+1))
             for i in range(n)]
    r.append(v[-1])
assert r[15] == 87811

def profiles(n, lo=1):
    if n == 0:
        yield ()
    for d in range(lo, min(n, 14)+1):
        for rest in profiles(n-d, d):
            yield (d,) + rest

@cache
def ways(s):
    return prod(comb(r[d]+j-1, j) for d,j in Counter(s).items())

@cache
def price(s):
    return ways(s)*(8*(min(sum(s), 29-sum(s))+1) + 12)

xs = list(profiles(29))
assert len(xs) == 4057 and sum(map(ways, xs)) == 10975442036
opts = [[(i,s[:i],s[i:]) for i in range(1,len(s))
         if max(ways(s[:i]),ways(s[i:])) <= 210000] for s in xs]
cuts = [min(z, key=lambda x:(max(ways(x[1]),ways(x[2])),ways(x[1])*ways(x[2]),
                             abs(sum(x[1])-sum(x[2])))) for z in opts]
uses = Counter(v for _,a,b in cuts for v in (a,b))
order = sorted(range(len(xs)), key=lambda j:(-ways(xs[j]), xs[j]))
for sweep in range(8):
    moved = 0
    for j in (order if sweep%2 == 0 else reversed(order)):
        old,a,b = cuts[j]
        uses[a] -= 1
        uses[b] -= 1
        def score(z):
            i,u,v = z
            return ((0 if uses[u] else price(u)) + (0 if uses[v] else price(v)),
                    ways(u)*ways(v), min(sum(u),sum(v)), i)
        i,u,v = cuts[j] = min(opts[j],key=score)
        uses.update((u,v))
        moved += old != i
    if not moved:
        break
live = sorted(v for v,k in uses.items() if k)
print("Unique-centroid plan:", len(live), "lists,", sum(map(ways,live)),
      "records,", sum(map(price,live)), "packed coefficient+metadata bytes", flush=True)
plan = "".join(f"{len(s)} {cut[0]} "+" ".join(map(str,s))+"\n" for s,cut in zip(xs,cuts))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using U=uint64_t; using W=__uint128_t; using Key=uint32_t;
constexpr U p=(U(1)<<61)-1;
U w[31];
inline U red(W z){
    U a=U(z),b=U(z>>64);
    U x=(a&p)+(a>>61)+((b<<3)&p)+(b>>58);
    x=(x&p)+(x>>61);
    return x>=p?x-p:x;
}
inline U sub(U a,U b){return a>=b?a-b:a+p-b;}
U pw(U a,U e){U z=1;while(e){if(e&1)z=red(W(z)*a);a=red(W(a)*a);e>>=1;}return z;}
struct Root{vector<int> ch;array<U,16> t{};U f=0;Key k=0;int d=0;};
vector<Root> R;
int e[16]={};
void gen(int d,int rem,int last,vector<int>& ch){
    if(rem){
        for(int i=min(last,e[rem]-1);i>=0;--i){
            ch.push_back(i);gen(d,rem-R[i].d,i,ch);ch.pop_back();
        }
        return;
    }
    Root x;x.ch=ch;x.d=d;x.t[1]=1;int h=1;
    for(int id:ch){
        const auto& b=R[id];array<W,16> a{};
        for(int i=1;i<=h;++i){
            a[i]+=W(x.t[i])*b.f;
            for(int j=1;j<=b.d;++j)a[i+j]+=W(x.t[i])*(p-b.t[j]);
        }
        h+=b.d;
        for(int i=1;i<=h;++i)x.t[i]=red(a[i]);
        x.k+=b.k;
    }
    W z=0;for(int i=1;i<=h;++i)z+=W(x.t[i])*w[i];
    x.f=red(z);
    if(d==1)x.k+=1u<<25;
    if(d==2)x.k+=1u<<20;
    if(d==3)x.k+=(1u<<15)+(ch.size()==2?(1u<<10):0u);
    if(d==4)x.k+=(ch.size()==3 || (ch.size()==1 && R[ch[0]].ch.size()==2))?1u:(1u<<5);
    R.push_back(move(x));
}
void init(){
    for(int i=1;i<=30;++i){U a=p+1-(U(1)<<i);w[i]=pw(a,p-2);assert(red(W(a)*w[i])==1);}
    vector<int> ch;R.reserve(150000);
    for(int d=1;d<=15;++d){gen(d,d-1,e[d-1]-1,ch);e[d]=R.size();}
    assert(e[15]-e[14]==87811);
}
void emit(int id,int parent,int& next){
    int u=next++;if(parent>=0)cout<<" ("<<parent<<","<<u<<")";
    for(int i:R[id].ch)emit(i,u,next);
}
using V=array<U,15>;
inline U dot(const V& a,const V& b){W z=0;for(int i=0;i<15;++i)z+=W(a[i])*b[i];return red(z);}
struct Group{Key k;vector<int> ids;vector<V> left,right;};
struct Batch{U n=0;vector<pair<int,int>> jobs;};
void balanced(double sec){
    auto start=chrono::steady_clock::now();
    map<Key,vector<int>> by;
    for(int i=e[14];i<e[15];++i)by[R[i].k].push_back(i);
    vector<Group> g;
    for(auto& kv:by){
        g.emplace_back();auto& a=g.back();a.k=kv.first;a.ids=move(kv.second);
        a.left.resize(a.ids.size());a.right.resize(a.ids.size());
        for(size_t t=0;t<a.ids.size();++t){
            const auto& x=R[a.ids[t]];
            for(int j=1;j<=15;++j){
                W z=0;for(int i=1;i<=15;++i)z+=W(x.t[i])*w[i+j];
                a.left[t][j-1]=sub(red(W(x.f)*w[j]),red(z));
                a.right[t][j-1]=x.t[j];
            }
        }
    }
    map<Key,Batch> batches;
    for(int a=0;a<int(g.size());++a)for(int b=a;b<int(g.size());++b){
        auto& t=batches[g[a].k+g[b].k];U x=g[a].ids.size(),y=g[b].ids.size();
        t.n+=a==b?x*(x+1)/2:x*y;t.jobs.emplace_back(a,b);
    }
    assert(batches.size()==22737);
    auto scan=[&](const Batch& t,auto fn){
        for(auto ab:t.jobs){
            const auto& a=g[ab.first];const auto& b=g[ab.second];
            for(size_t i=0;i<a.ids.size();++i)
                for(size_t j=ab.first==ab.second?i:0;j<b.ids.size();++j)
                    fn(dot(a.left[i],b.right[j]),a.ids[i],b.ids[j]);
        }
    };
    U prefix=0,checked=0,xorv=0;int ix=0;
    for(const auto& kv:batches){
        if(ix<16015){prefix+=kv.second.n;++ix;continue;}
        assert(prefix==3161917733ULL);
        if(checked && chrono::duration<double>(chrono::steady_clock::now()-start).count()>sec)break;
        const auto& t=kv.second;
        vector<U> arr;arr.reserve(t.n);
        scan(t,[&](U v,int,int){arr.push_back(v);xorv^=v;});
        assert(arr.size()==t.n);
        sort(arr.begin(),arr.end());
        vector<U> ties;
        for(size_t i=1;i<arr.size();++i)if(arr[i]==arr[i-1] &&
            (ties.empty() || arr[i]!=ties.back()))ties.push_back(arr[i]);
        if(!ties.empty()){
            cout<<"BALANCED TIE index="<<ix<<" key="<<kv.first<<endl;
            scan(t,[&](U v,int a,int b){
                if(!binary_search(ties.begin(),ties.end(),v))return;
                cout<<"residue="<<v<<" edges:";int next=0;emit(a,-1,next);emit(b,0,next);cout<<endl;
            });
            break;
        }
        checked+=t.n;++ix;
    }
    cout<<"BALANCED screened [16015,"<<ix<<") count="<<checked<<" xor="<<xorv
        <<" cumulative count="<<prefix+checked<<" cumulative xor="<<(xorv^2142318487290234195ULL)<<endl;
    if(ix==22737)assert(prefix+checked==3855429766ULL);
}
using Tab=unordered_map<Key,U>;
void census(){
    array<Tab,15> roots;
    for(int i=0;i<e[14];++i)++roots[R[i].d][R[i].k];
    array<Tab,30> f;f[0][0]=1;
    for(int n=1;n<=29;++n){
        for(int d=1;d<=min(n,14);++d)for(int k=1;k*d<=n;++k)
            for(const auto& [rk,m]:roots[d]){
                Key add=k*rk;U wt=d*m;
                for(const auto& [key,v]:f[n-k*d])f[n][key+add]+=wt*v;
            }
        for(auto& kv:f[n]){assert(kv.second%n==0);kv.second/=n;}
    }
    U total=0,big=0,single=0;Key peak=0;map<int,U> leaves;
    for(const auto& [key,v]:f[29]){
        total+=v;leaves[key>>25]+=v;single+=v==1;
        if(v>big || (v==big && key<peak)){big=v;peak=key;}
    }
    assert(total==10975442036ULL);
    cout<<"UNIQUE census (not residue comparisons): full batches="<<f[29].size()
        <<" total="<<total<<" singleton="<<single<<" largest="<<big<<" key=";
    for(int s=25;s>=0;s-=5)cout<<((peak>>s)&31)<<(s?",":"\n");
    cout<<"Unique population by leaves:";
    for(auto [k,v]:leaves)cout<<" "<<k<<":"<<v;
    cout<<endl;
}
void enumkeys(const vector<int>& s,int j,int prev,Key k,Tab& counts){
    if(j==int(s.size())){++counts[k];return;}
    int d=s[j],lo=(j && s[j-1]==d)?prev:e[d-1];
    for(int i=lo;i<e[d];++i)enumkeys(s,j+1,i,k+R[i].k,counts);
}
void planstats(){
    map<vector<int>,int> lookup;vector<vector<int>> lists;vector<pair<int,int>> jobs;
    auto get=[&](vector<int> s){
        auto it=lookup.find(s);if(it!=lookup.end())return it->second;
        int idx=lists.size();lookup[s]=idx;lists.push_back(move(s));return idx;
    };
    int n,m;
    while(cin>>n>>m){
        vector<int> ds(n);for(int& v:ds)cin>>v;assert(cin && 0<m && m<n);
        int a=get(vector<int>(ds.begin(),ds.begin()+m));
        int b=get(vector<int>(ds.begin()+m,ds.end()));jobs.emplace_back(a,b);
    }
    assert(jobs.size()==4057);
    vector<U> groups;vector<map<Key,U>> coarse;
    U ng=0,records=0,bytes=0;
    for(const auto& s:lists){
        Tab tab;enumkeys(s,0,-1,0,tab);
        int d=0;for(int i:s)d+=i;
        coarse.emplace_back();
        for(const auto [k,v]:tab){
            ++coarse.back()[k>>20];records+=v;bytes+=8*v*(min(d,29-d)+1);
        }
        ng+=tab.size();groups.push_back(tab.size());
    }
    U all=0,peak=0;map<Key,U> cj;
    for(auto [a,b]:jobs){
        all+=groups[a]*groups[b];
        for(auto [k,x]:coarse[a])for(auto [l,y]:coarse[b])cj[k+l]+=x*y;
    }
    U check=0;for(auto [k,v]:cj){peak=max(peak,v);check+=v;}assert(check==all);
    cout<<"UNIQUE plan census: lists="<<lists.size()<<" records="<<records
        <<" coefficient bytes="<<bytes<<" groups="<<ng<<" group-pair jobs="<<all
        <<" max jobs per (leaves,b)="<<peak<<endl;
}
int main(int argc,char** argv){
    init();census();planstats();balanced(stod(argv[1]));
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "Native compiler needed for the residue screen"
with tempfile.TemporaryDirectory(prefix="ps30-", dir=".") as tmp:
    exe = str(Path(tmp).resolve()/"run")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True,timeout=40)
    remaining = max(1, int(287-(time.monotonic()-t0)))
    subprocess.run([exe,str(max(1,remaining-35))],input=plan,text=True,
                   check=True,timeout=remaining)
```
