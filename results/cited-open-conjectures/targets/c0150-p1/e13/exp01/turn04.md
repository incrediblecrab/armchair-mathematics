```python
from collections import Counter
from functools import cache
from math import comb, prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

start_batch = 0
started = time.monotonic()
r = [0]
for n in range(1, 15):
    v = [1] + [0]*(n-1)
    for d in range(1, n):
        v = [sum(v[i-j*d]*comb(r[d]+j-1, j) for j in range(i//d+1))
             for i in range(n)]
    r.append(v[-1])

def profiles(n, lo=1):
    if not n:
        yield ()
    for d in range(lo, min(n, 14)+1):
        for s in profiles(n-d, d):
            yield (d,)+s

@cache
def ways(s):
    return prod(comb(r[d]+j-1, j) for d,j in Counter(s).items())

@cache
def price(s):
    return ways(s)*(8*(min(sum(s),29-sum(s))+1)+12)

xs = list(profiles(29))
opts = [[(i,s[:i],s[i:]) for i in range(1,len(s))
         if max(ways(s[:i]),ways(s[i:])) <= 210000] for s in xs]
cuts = [min(z,key=lambda x:(max(ways(x[1]),ways(x[2])),ways(x[1])*ways(x[2]),
                            abs(sum(x[1])-sum(x[2])))) for z in opts]
uses = Counter(v for _,a,b in cuts for v in (a,b))
order = sorted(range(len(xs)),key=lambda j:(-ways(xs[j]),xs[j]))
for sweep in range(8):
    moved = 0
    for j in (order if sweep%2 == 0 else reversed(order)):
        old,a,b = cuts[j]
        uses[a] -= 1
        uses[b] -= 1
        i,u,v = cuts[j] = min(opts[j],key=lambda z:
            ((0 if uses[z[1]] else price(z[1]))+(0 if uses[z[2]] else price(z[2])),
             ways(z[1])*ways(z[2]),min(sum(z[1]),sum(z[2])),z[0]))
        uses.update((u,v))
        moved += i != old
    if not moved:
        break
assert len(xs)==4057 and sum(map(ways,xs))==10975442036
plan = "".join(f"{len(s)} {cut[0]} "+" ".join(map(str,s))+"\n" for s,cut in zip(xs,cuts))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;using W=__uint128_t;using K=uint32_t;
using Clock=chrono::steady_clock;
constexpr U p=(U(1)<<61)-1;
U w[31];
inline U red(W z){
    U a=U(z),b=U(z>>64);
    U x=(a&p)+(a>>61)+((b<<3)&p)+(b>>58);
    x=(x&p)+(x>>61);return x>=p?x-p:x;
}
U pw(U a,U e){U z=1;while(e){if(e&1)z=red(W(z)*a);a=red(W(a)*a);e>>=1;}return z;}
using Poly=array<U,30>;
struct Root{vector<int> ch;Poly h{};K k=0;int d=0;};
vector<Root> R;int en[15]={};
Poly mul(const Poly& a,int d,const Root& r){
    array<W,30> t{};Poly z{};
    for(int i=0;i<=d;++i)for(int j=0;j<=r.d;++j)t[i+j]+=W(a[i])*r.h[j];
    for(int i=0;i<=d+r.d;++i)z[i]=red(t[i]);
    return z;
}
void rootgen(int n,int rem,int last,vector<int>& ch){
    if(rem){
        for(int i=min(last,en[rem]-1);i>=0;--i){
            ch.push_back(i);rootgen(n,rem-R[i].d,i,ch);ch.pop_back();
        }
        return;
    }
    Root x;x.ch=ch;x.d=n;
    Poly a{};a[0]=1;int d=0;
    for(int id:ch){a=mul(a,d,R[id]);d+=R[id].d;x.k+=R[id].k;}
    W z=0;
    for(int j=0;j<=d;++j){z+=W(a[j])*w[j+1];x.h[j+1]=a[j]?p-a[j]:0;}
    x.h[0]=red(z);
    if(n==1)x.k+=1u<<25;
    if(n==2)x.k+=1u<<20;
    if(n==3)x.k+=(1u<<15)+(ch.size()==2?(1u<<10):0u);
    if(n==4)x.k+=(ch.size()==3 || (ch.size()==1 && R[ch[0]].ch.size()==2))?1u:(1u<<5);
    R.push_back(move(x));
}
using Tab=unordered_map<K,U>;
vector<pair<K,U>> census(){
    array<Tab,15> rt;
    for(auto& x:R)++rt[x.d][x.k];
    array<Tab,30> f;f[0][0]=1;
    for(int n=1;n<=29;++n){
        for(int d=1;d<=min(n,14);++d)for(int j=1;j*d<=n;++j)
            for(auto [rk,m]:rt[d])for(auto [k,v]:f[n-j*d])f[n][k+j*rk]+=d*m*v;
        for(auto& kv:f[n]){assert(kv.second%n==0);kv.second/=n;}
    }
    vector<pair<K,U>> out(f[29].begin(),f[29].end());sort(out.begin(),out.end());
    U n=0;for(auto a:out)n+=a.second;
    assert(out.size()==27242 && n==10975442036ULL);return out;
}
struct Meta{int first,last,ord;};
struct Group{K key;int begin,end;};
struct List{
    vector<int> s;int d=0,h=0;
    vector<Meta> m;vector<Group> g;vector<U> v;
};
vector<List> lists;
struct Job{int a,b;bool boundary;};
vector<Job> jobs;
void materialize(List& l){
    vector<K> keys;vector<Meta> meta;vector<U> vals;
    auto rec=[&](auto& self,unsigned j,int deg,const Poly& a,K k,int first,int last)->void{
        if(j==l.s.size()){
            int ord=keys.size();keys.push_back(k);meta.push_back({first,last,ord});
            if(deg<15)vals.insert(vals.end(),a.begin(),a.begin()+l.h);
            else for(int i=0;i<l.h;++i){
                W z=0;for(int u=0;u<=deg;++u)z+=W(a[u])*w[1+i+u];
                vals.push_back(red(z));
            }
            return;
        }
        int d=l.s[j],lo=(j && l.s[j-1]==d)?last:en[d-1];
        for(int i=lo;i<en[d];++i)
            self(self,j+1,deg+d,mul(a,deg,R[i]),k+R[i].k,j?first:i,i);
    };
    l.d=accumulate(l.s.begin(),l.s.end(),0);l.h=1+min(l.d,29-l.d);
    Poly one{};one[0]=1;rec(rec,0,0,one,0,-1,-1);
    vector<int> perm(keys.size());iota(perm.begin(),perm.end(),0);
    stable_sort(perm.begin(),perm.end(),[&](int a,int b){return keys[a]<keys[b];});
    l.m.reserve(perm.size());l.v.resize(vals.size());
    for(int j:perm){
        int pos=l.m.size();
        if(l.g.empty() || l.g.back().key!=keys[j])l.g.push_back({keys[j],pos,pos});
        ++l.g.back().end;l.m.push_back(meta[j]);
        if(pos>l.g.back().begin)assert(l.m[pos-1].first<=l.m[pos].first);
        copy_n(&vals[size_t(j)*l.h],l.h,&l.v[size_t(pos)*l.h]);
    }
}
vector<int> decode(const List& l,int ord){
    vector<int> ids;
    auto f=[&](auto& self,unsigned j)->bool{
        if(j==l.s.size())return ord--==0;
        int d=l.s[j],lo=(j && l.s[j-1]==d)?ids.back():en[d-1];
        for(int i=lo;i<en[d];++i){
            ids.push_back(i);if(self(self,j+1))return true;ids.pop_back();
        }
        return false;
    };
    bool ok=f(f,0);assert(ok);return ids;
}
void emit(int id,int par,int& next){
    int u=next++;cout<<" ("<<par<<","<<u<<")";
    for(int i:R[id].ch)emit(i,u,next);
}
void candidate(const List& a,int i,const List& b,int j,U val){
    auto ids=decode(a,a.m[i].ord);auto bs=decode(b,b.m[j].ord);
    ids.insert(ids.end(),bs.begin(),bs.end());assert(is_sorted(ids.begin(),ids.end()));
    cout<<"residue="<<val<<" canonical centroid child IDs=";
    for(int id:ids)cout<<id<<",";
    cout<<" edges:";int next=1;for(int id:ids)emit(id,0,next);assert(next==30);cout<<endl;
}
template<int H> inline U dot(const U* a,const U* b){
    W z=0;for(int i=0;i<H;++i)z+=W(a[i])*b[i];return red(z);
}
struct Slot{int pos,end;};
struct Output{
    vector<U> vals;unordered_map<K,Slot> slots;vector<U> wanted;
};
template<int H,bool Replay>
void block(const List& a,const Group& ga,const List& b,const Group& gb,bool boundary,
           Output& o,Slot& slot){
    int pos=slot.pos;
    for(int i=ga.begin;i<ga.end;++i){
        int lo=gb.begin;
        if(boundary)lo=lower_bound(b.m.begin()+lo,b.m.begin()+gb.end,a.m[i].last,
            [](const Meta& x,int v){return x.first<v;})-b.m.begin();
        assert(pos+gb.end-lo<=slot.end);
        const U* x=a.v.data()+size_t(i)*H;
        const U* y=b.v.data()+size_t(lo)*H;
        for(int j=lo;j<gb.end;++j,y+=H){
            U v=dot<H>(x,y);
            if constexpr(Replay){
                if(binary_search(o.wanted.begin(),o.wanted.end(),v))candidate(a,i,b,j,v);
                ++pos;
            }else o.vals[pos++]=v;
        }
    }
    slot.pos=pos;
}
template<bool Replay> void scan(K low,K high,Output& out){
    using Fn=void(*)(const List&,const Group&,const List&,const Group&,bool,Output&,Slot&);
    static const Fn kernel[]={nullptr,block<1,Replay>,block<2,Replay>,block<3,Replay>,
        block<4,Replay>,block<5,Replay>,block<6,Replay>,block<7,Replay>,block<8,Replay>,
        block<9,Replay>,block<10,Replay>,block<11,Replay>,block<12,Replay>,block<13,Replay>,
        block<14,Replay>,block<15,Replay>};
    for(auto job:jobs){
        const List* aa=&lists[job.a];const List* bb=&lists[job.b];
        bool swapgroups=aa->g.size()>bb->g.size();
        const auto& outer=swapgroups?bb->g:aa->g;
        const auto& inner=swapgroups?aa->g:bb->g;
        auto fn=kernel[aa->h];assert(aa->h==bb->h);
        for(const auto& g:outer){
            if(g.key+inner.front().key>high)break;
            if(g.key+inner.back().key<low)continue;
            K lo=low>g.key?low-g.key:0;
            auto at=lower_bound(inner.begin(),inner.end(),lo,
                [](const Group& x,K key){return x.key<key;});
            for(;at!=inner.end() && g.key+at->key<=high;++at){
                auto it=out.slots.find(g.key+at->key);assert(it!=out.slots.end());
                fn(*aa,swapgroups?*at:g,*bb,swapgroups?g:*at,job.boundary,out,it->second);
            }
        }
    }
}
void repeats(U* a,int n,int shift,vector<U>& ties){
    if(n<2)return;
    if(n<32 || (shift<0 && n>16384)){
        sort(a,a+n);
        for(int i=1;i<n;++i)if(a[i]==a[i-1])ties.push_back(a[i]);
        return;
    }
    if(n<=16384){
        static U table[32768];int sz=1;while(sz<2*n)sz*=2;
        memset(table,0,sz*sizeof(U));
        for(int i=0;i<n;++i){
            U x=a[i]+1;unsigned j=unsigned(a[i])&(sz-1);
            while(table[j] && table[j]!=x)j=(j+1)&(sz-1);
            if(table[j])ties.push_back(a[i]);
            table[j]=x;
        }
        return;
    }
    int counts[256]={},ends[256],next[256];
    auto bucket=[&](U x){return unsigned((x>>shift)&255);};
    for(int i=0;i<n;++i)++counts[bucket(a[i])];
    int s=0;for(int j=0;j<256;++j){next[j]=s;s+=counts[j];ends[j]=s;}
    for(unsigned b=0;b<256;++b){
        while(next[b]<ends[b]){
            unsigned j=bucket(a[next[b]]);
            if(j==b){++next[b];continue;}
            assert(next[j]<ends[j]);swap(a[next[b]],a[next[j]++]);
        }
    }
    for(int j=0;j<256;++j)repeats(a+ends[j]-counts[j],counts[j],shift-8,ties);
}
int main(int argc,char** argv){
    auto t0=Clock::now();
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-t0).count();};
    for(int i=1;i<=30;++i){U d=p+1-(U(1)<<i);w[i]=pw(d,p-2);assert(red(W(d)*w[i])==1);}
    vector<int> ch;R.reserve(55000);
    for(int d=1;d<=14;++d){rootgen(d,d-1,en[d-1]-1,ch);en[d]=R.size();}
    assert(en[14]-en[13]==32973);
    auto counts=census();map<vector<int>,int> lookup;
    auto get=[&](vector<int> s){
        auto it=lookup.find(s);if(it!=lookup.end())return it->second;
        int id=lists.size();lookup[s]=id;lists.emplace_back();lists.back().s=move(s);return id;
    };
    int n,m;
    while(cin>>n>>m){
        vector<int> ds(n);for(int& v:ds)cin>>v;
        assert(cin && is_sorted(ds.begin(),ds.end()) && 0<m && m<n &&
               accumulate(ds.begin(),ds.end(),0)==29);
        int a=get(vector<int>(ds.begin(),ds.begin()+m));
        int b=get(vector<int>(ds.begin()+m,ds.end()));
        jobs.push_back({a,b,ds[m-1]==ds[m]});
    }
    assert(jobs.size()==4057);
    size_t records=0;
    for(auto& l:lists){materialize(l);records+=l.m.size();}
    assert(records==2097202);
    // Compare the split bilinear form with a direct product at the centroid
    // on a deterministic representative of every branch-size profile.
    for(auto job:jobs){
        auto& a=lists[job.a];auto& b=lists[job.b];Poly f{};f[0]=1;int deg=0;
        for(auto l:{&a,&b})for(int d:l->s){f=mul(f,deg,R[en[d-1]]);deg+=d;}
        W z=0;for(int j=0;j<=deg;++j)z+=W(f[j])*w[j+1];
        auto first=[](const List& l)->const U*{
            for(size_t j=0;j<l.m.size();++j)if(l.m[j].ord==0)return &l.v[j*l.h];
            abort();
        };
        auto x=first(a),y=first(b);W h=0;for(int j=0;j<a.h;++j)h+=W(x[j])*y[j];
        assert(red(h)==red(z));
    }
    // Exercise both duplicate detectors with planted ties, including zero.
    vector<U> probes(55000);for(int i=0;i<int(probes.size());++i)probes[i]=red(W(i)*91487419813715ULL);
    probes[12973]=0;probes[39997]=probes[41];vector<U> tied;
    repeats(probes.data(),probes.size(),53,tied);sort(tied.begin(),tied.end());
    assert(tied.size()==2 && tied[0]==0 && tied[1]==red(W(41)*91487419813715ULL));
    int start=stoi(argv[1]),ix=start;double seconds=stod(argv[2]),notify=45;
    U prefix=0,checked=0,xorv=0;for(int j=0;j<start;++j)prefix+=counts[j].second;
    cout<<"UNIQUE ready: start="<<ix<<" prefix="<<prefix<<" setup seconds="<<elapsed()<<endl;
    while(ix<int(counts.size()) && elapsed()<seconds){
        int end=ix+1;U size=counts[ix].second;
        while(end<int(counts.size()) && size+counts[end].second<=5000000)
            size+=counts[end++].second;
        Output out;out.vals.resize(size);
        int offset=0;
        for(int j=ix;j<end;++j){
            int next=offset+int(counts[j].second);
            out.slots.emplace(counts[j].first,Slot{offset,next});offset=next;
        }
        assert(U(offset)==size);
        scan<false>(counts[ix].first,counts[end-1].first,out);
        for(int j=ix;j<end;++j){
            K k=counts[j].first;auto& slot=out.slots.at(k);assert(slot.pos==slot.end);
            int pop=counts[j].second,lo=slot.end-pop;
            vector<U> ties;repeats(out.vals.data()+lo,pop,53,ties);
            if(!ties.empty()){
                sort(ties.begin(),ties.end());ties.erase(unique(ties.begin(),ties.end()),ties.end());
                cout<<"UNIQUE TIED index="<<j<<" key="<<k<<" distinct repeated residues="<<ties.size()<<endl;
                Output replay;replay.wanted=move(ties);replay.slots.emplace(k,Slot{0,pop});
                scan<true>(k,k,replay);assert(replay.slots.at(k).pos==pop);
                cout<<"collision-free indices=["<<start<<","<<j<<") count="<<checked<<endl;
                return 0;
            }
            for(int z=lo;z<slot.end;++z)xorv^=out.vals[z];
            checked+=pop;
        }
        ix=end;
        if(elapsed()>notify){
            cout<<"checkpoint next="<<ix<<" screened="<<checked<<" xor="<<xorv<<endl;notify+=45;
        }
    }
    cout<<"UNIQUE collision-free indices=["<<start<<","<<ix<<") count="<<checked
        <<" prefix before start="<<prefix<<" xor="<<xorv<<" next="<<ix<<"/"<<counts.size()
        <<" elapsed="<<elapsed()<<endl;
    if(ix==int(counts.size()))assert(prefix+checked==10975442036ULL);
}
'''
cc = shutil.which("c++") or shutil.which("clang++") or shutil.which("g++")
assert cc
with tempfile.TemporaryDirectory(prefix="ps30-",dir=".") as tmp:
    exe = str(Path(tmp).resolve()/"unique")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True,timeout=60)
    remaining = int(292-(time.monotonic()-started))
    assert remaining>20
    subprocess.run([exe,str(start_batch),str(remaining-10)],input=plan,
                   text=True,check=True,timeout=remaining)
```
