```python
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
from time import monotonic
import shutil
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
const U I=0xfedcba9876543210ULL;
int im(U x,int i){return (x>>(4*i))&15;}
U sw(U x,int i,int j){U d=im(x,i)^im(x,j);return x^(d<<(4*i))^(d<<(4*j));}
U mul(U x,U y){U z=0;for(int i=0;i<16;++i)z|=U(im(y,im(x,i)))<<(4*i);return z;}
U hash64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
double sec(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Map {
    vector<U> key;vector<int> val;size_t mask,n=0;
    Map(size_t expect){size_t k=32;while(k*0.68<expect)k*=2;key.resize(k);val.resize(k);mask=k-1;}
    size_t slot(U x)const{size_t i=hash64(x)&mask;while(val[i]&&key[i]!=x)i=(i+1)&mask;return i;}
    int get(U x)const{return val[slot(x)];}
    void put(U x,int id){size_t i=slot(x);assert(!val[i]&&n<0.92*(mask+1));key[i]=x;val[i]=id;++n;}
    void del(U x){size_t h=slot(x);assert(val[h]);for(size_t j=(h+1)&mask;val[j];j=(j+1)&mask){
        size_t k=hash64(key[j])&mask;
        if(((j-k)&mask)>=((j-h)&mask)){key[h]=key[j];val[h]=val[j];h=j;}
    }val[h]=0;--n;}
};
struct Rel{int a,b,c,d;bool tri;};
struct Edge{int j,t;};
int main(int argc,char**argv){
    assert(argc==7);
    int m=stoi(argv[1]),branch=stoi(argv[2]),seed=stoi(argv[3]);
    double balance_time=stod(argv[4]),color_time=stod(argv[5]);mt19937 rng(seed);
    U p=I;vector<vector<int>> cycles=branch==5?vector<vector<int>>{{0,1,2,3,4}}:vector<vector<int>>{{0,1,2,3},{4,5}};
    for(auto cy:cycles)for(int k=0;k<(int)cy.size();++k)
        p=(p&~(15ULL<<(4*cy[k])))|(U(cy[(k+1)%cy.size()])<<(4*cy[k]));
    vector<pair<int,int>> ti,priv,all;
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){all.emplace_back(i,j);if(j<m)ti.emplace_back(i,j);}
    for(int a=m;a<16;++a)for(int i=0;i<m;++i)priv.emplace_back(i,a);
    for(int a=m;a<16;++a)for(int b=a+1;b<16;++b)priv.emplace_back(a,b);
    int K=priv.size(),goal=K-(m<14?4:5);
    vector<U> row={0},mid={0};Map rows(440000),mids(17000);
    for(U pin:{I,p})for(int b=1;b<m;++b)for(int d=b+1;d<m;++d)
      for(int a=0;a<b;++a)for(int h=0;h<d;++h){
        U z=sw(sw(I,a,b),h,d),v=mul(z,pin);
        if(!mids.get(v)){mids.put(v,mid.size());mid.push_back(v);}
        for(int f=d+1;f<m;++f)for(int e=0;e<f;++e){
            U g=mul(sw(z,e,f),pin);
            if(!rows.get(g)){rows.put(g,row.size());row.push_back(g);}
        }
    }
    int N=row.size()-1,H=mid.size()-1;
    vector<vector<int>> star(H+1),through(N+1);
    vector<int> load(H+1),who(N+1);
    for(int h=1;h<=H;++h)for(auto [i,j]:ti){
        int r=rows.get(sw(mid[h],i,j));if(r){star[h].push_back(r);through[r].push_back(h);++load[h];}
    }
    vector<U> center={0};vector<vector<int>> hits(1);vector<int> spare;
    Map occ((size_t)N*ti.size()/5+512);
    auto put=[&](U x){
        int id;if(spare.empty()){id=center.size();center.push_back(x);hits.emplace_back();}
        else{id=spare.back();spare.pop_back();center[id]=x;}
        for(auto [i,j]:ti){U y=sw(x,i,j);occ.put(y,id);int r=rows.get(y);
            if(r){assert(!who[r]);who[r]=id;hits[id].push_back(r);for(int h:through[r])--load[h];}}
    };
    auto erase=[&](int id){assert(id>2&&center[id]);
        for(auto [i,j]:ti)occ.del(sw(center[id],i,j));
        for(int r:hits[id]){who[r]=0;for(int h:through[r])++load[h];}
        center[id]=0;hits[id].clear();spare.push_back(id);
    };
    auto freec=[&](U x){for(auto [i,j]:ti)if(occ.get(sw(x,i,j)))return false;return true;};
    auto weight=[&](int h){int d=max(0,load[h]-goal);return d*d;};
    // Prioritize rows in both midpoint systems. Score free centers by their
    // literal hits and by the loads of the even midpoint stars they relieve.
    auto greedy=[&](int r){
        if(who[r])return;
        int best=-1;U choice=0;
        for(auto [i,j]:ti){U x=sw(row[r],i,j);if(!freec(x))continue;
            int sc=0;for(auto [k,l]:ti){int s=rows.get(sw(x,k,l));if(!s)continue;
                sc+=120;for(int h:through[s])sc+=min(24,max(0,load[h]-goal));}
            sc=sc*256+int(rng()&255);if(sc>best){best=sc;choice=x;}
        }if(choice)put(choice);
    };
    put(I);put(p);
    vector<int> order(N);iota(order.begin(),order.end(),1);shuffle(order.begin(),order.end(),rng);
    stable_sort(order.begin(),order.end(),[&](int a,int b){return through[a].size()>through[b].size();});
    for(int r:order)greedy(r);
    auto stats=[&](){int over=0,peak=0;long sum=0;for(int h=1;h<=H;++h){
        over+=load[h]>K;peak=max(peak,load[h]);sum+=weight(h);}
        cout<<" residual="<<count(who.begin()+1,who.end(),0)<<" peak="<<peak<<" stars-over-K="<<over<<" pressure="<<sum;
    };
    cout<<"branch="<<branch<<" m="<<m<<" seed="<<seed<<" rows="<<N<<" private="<<K<<" greedy";stats();cout<<endl;
    double end=sec()+balance_time;int moves=0;
    vector<int> delta(H+1),stamp(H+1);int tick=0;
    while(sec()<end){
        int peak=*max_element(load.begin()+1,load.end());
        if(peak<=goal)break;
        int h0=0,n0=0;for(int h=1;h<=H;++h)if(load[h]==peak&&rng()%++n0==0)h0=h;
        int r=0,n1=0;for(int a:star[h0])if(!who[a]&&rng()%++n1==0)r=a;
        assert(r);
        int best=INT32_MAX;U choice=0;vector<int> eject;
        for(auto [i,j]:ti){
            U x=sw(row[r],i,j);int victims[120],nv=0,gain[120],ng=0;bool locked=false;
            for(auto [k,l]:ti){U y=sw(x,k,l);int id=occ.get(y);
                if(id==1||id==2){locked=true;break;}
                if(id&&find(victims,victims+nv,id)==victims+nv)victims[nv++]=id;
                int s=rows.get(y);if(s)gain[ng++]=s;
            }
            if(locked)continue;
            ++tick;vector<int> touched;
            auto bump=[&](int s,int z){for(int h:through[s]){
                if(stamp[h]!=tick){stamp[h]=tick;delta[h]=0;touched.push_back(h);}delta[h]+=z;}};
            int loss=0;for(int q=0;q<nv;++q){loss+=hits[victims[q]].size();for(int s:hits[victims[q]])bump(s,1);}
            for(int q=0;q<ng;++q)bump(gain[q],-1);
            int df=0;for(int h:touched){int d=max(0,load[h]+delta[h]-goal);df+=d*d-weight(h);}
            int sc=(16*df+loss-ng)*128+int(rng()&127);
            if(sc<best){best=sc;choice=x;eject.assign(victims,victims+nv);}
        }
        if(!choice)continue;
        vector<int> displaced;
        for(int id:eject){displaced.insert(displaced.end(),hits[id].begin(),hits[id].end());erase(id);}
        put(choice);shuffle(displaced.begin(),displaced.end(),rng);
        for(int s:displaced)greedy(s);
        ++moves;
    }
    cout<<"balanced moves="<<moves;stats();cout<<endl;
    vector<U> centers;for(U x:center)if(x)centers.push_back(x);
    assert(centers[0]==I&&centers[1]==p);
    vector<U> rem;Map resid(N);
    for(int r=1;r<=N;++r)if(!who[r]){rem.push_back(row[r]);resid.put(row[r],rem.size());}
    int n=rem.size();
    vector<Rel> rel;for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k){
        rel.push_back({i,j,j,k,true});rel.push_back({i,j,i,k,true});
        for(int l=k+1;l<m;++l){rel.push_back({i,j,k,l,false});rel.push_back({i,k,j,l,false});rel.push_back({i,l,j,k,false});}
    }
    vector<array<int8_t,2>> extra(rel.size()*K,{-1,-1});
    for(int t=0;t<(int)rel.size();++t){auto [a,b,c,d,tri]=rel[t];
        for(int h=0;h<16-m;++h){int s=h*m;
            if(tri){extra[t*K+s+a]={(int8_t)(s+b),(int8_t)(s+d)};extra[t*K+s+b]={(int8_t)(s+a),(int8_t)(s+d)};
                    extra[t*K+s+d]={(int8_t)(s+a),(int8_t)(s+b)};}
            else{extra[t*K+s+a][0]=s+b;extra[t*K+s+b][0]=s+a;extra[t*K+s+c][0]=s+d;extra[t*K+s+d][0]=s+c;}
        }
    }
    vector<vector<Edge>> adj(n);long edges=0;
    for(int i=0;i<n;++i)for(int t=0;t<(int)rel.size();++t){auto [a,b,c,d,tri]=rel[t];
        U x=sw(sw(rem[i],a,b),c,d);if(x<=rem[i])continue;
        int j=resid.get(x)-1;if(j<0)continue;adj[i].push_back({j,t});adj[j].push_back({i,t});++edges;
    }
    vector<int> col(n,-1),pos(n,-1),bad,ord(n);vector<int16_t> cost(size_t(n)*K);
    auto sync=[&](int v){bool active=col[v]>=0&&cost[size_t(v)*K+col[v]];
        if(active&&pos[v]<0){pos[v]=bad.size();bad.push_back(v);}
        if(!active&&pos[v]>=0){int w=bad.back();bad[pos[v]]=w;pos[w]=pos[v];pos[v]=-1;bad.pop_back();}
    };
    auto edit=[&](int v,int z,int d){for(auto [w,t]:adj[v]){auto a=&cost[size_t(w)*K];a[z]+=d;
        for(int b:extra[t*K+z])if(b>=0)a[b]+=d;sync(w);}};
    iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),rng);
    stable_sort(ord.begin(),ord.end(),[&](int i,int j){return adj[i].size()>adj[j].size();});
    int conflicts=0;
    for(int v:ord){int best=INT32_MAX,z=-1;for(int k=0;k<K;++k){
        int sc=65536*cost[size_t(v)*K+k]+int(rng()&65535);if(sc<best){best=sc;z=k;}}
        conflicts+=cost[size_t(v)*K+z];col[v]=z;edit(v,z,1);sync(v);
    }
    int best=conflicts,initial=conflicts,steps=0,last=0;
    vector<int> saved=col,tabu(size_t(n)*K);
    end=sec()+color_time;
    while(conflicts&&sec()<end){assert(!bad.empty());
        int v=bad[rng()%bad.size()],old=col[v],z=-1,score=INT32_MAX;
        auto a=&cost[size_t(v)*K];
        for(int k=0;k<K;++k)if(k!=old){
            int d=a[k]-a[old],pen=(tabu[size_t(v)*K+k]>steps&&conflicts+d>=best)?3:0;
            int sc=65536*(d+pen)+int(rng()&65535);
            if(sc<score){score=sc;z=k;}
        }
        if(steps-last>5000&&rng()%100==0)z=rng()%K;
        conflicts+=a[z]-a[old];edit(v,old,-1);col[v]=z;edit(v,z,1);sync(v);
        tabu[size_t(v)*K+old]=steps+6+rng()%12;++steps;
        if(conflicts<best){best=conflicts;last=steps;saved=col;}
    }
    cout<<"private graph edges="<<edges<<" initial/best conflicting pairs="<<initial<<"/"<<best<<" steps="<<steps<<endl;
    vector<char> kept(n);for(int i:ord){int z=saved[i];bool ok=true;
        for(auto [j,t]:adj[i])if(kept[j]){
            auto e=extra[t*K+z];if(saved[j]==z||saved[j]==e[0]||saved[j]==e[1]){ok=false;break;}}
        if(ok){kept[i]=1;auto [a,b]=priv[z];centers.push_back(sw(rem[i],a,b));}
    }
    vector<U> odd;odd.reserve(120*centers.size());
    for(U x:centers){int mask=0,par=0;for(int i=0;i<16;++i){mask|=1<<im(x,i);for(int j=0;j<i;++j)par^=im(x,j)>im(x,i);}
        assert(mask==65535&&!par);for(auto [i,j]:all){
            U clear=~((15ULL<<(4*i))|(15ULL<<(4*j)));
            odd.push_back((x&clear)|(U(im(x,i))<<(4*j))|(U(im(x,j))<<(4*i)));
        }}
    sort(odd.begin(),odd.end());assert(adjacent_find(odd.begin(),odd.end())==odd.end());
    int verified=0;for(int r=1;r<=N;++r)verified+=binary_search(odd.begin(),odd.end(),row[r]);
    assert(verified==N-n+count(kept.begin(),kept.end(),1));
    sort(centers.begin(),centers.end());ofstream f(argv[6],ios::binary);
    for(U x:centers)for(int j=0;j<16;++j)f.put(im(x,j));f.close();assert(f.good());
    cout<<"CERTIFIED "<<verified<<"/"<<N<<" interior="<<centers.size()-count(kept.begin(),kept.end(),1)
        <<" centers="<<centers.size()<<" distinct-odd="<<odd.size()<<endl;
}
'''
with TemporaryDirectory(prefix="s16-rebalance-") as d:
    wd=Path(d)
    (wd/"x.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(wd/"x.cpp"), "-o", str(wd/"x")], check=True)
    start=monotonic()
    for m,branch,bt,ct,cap in [(13,5,12,10,37),(14,5,24,32,78),(14,42,24,32,78),
                               (15,5,16,12,60),(15,42,12,10,52)]:
        left=282-(monotonic()-start)
        if left<25:
            break
        cert=wd/f"cert-{m}-{branch}"
        try:
            subprocess.run([str(wd/"x"), str(m), str(branch), str(161000+m*100+branch),
                            str(bt), str(ct), str(cert)], timeout=min(cap,left), check=True)
        except subprocess.TimeoutExpired:
            print("run limit, no UNSAT inference", m,branch,flush=True)
        if cert.is_file():
            print("direct16 SHA256",sha256(cert.read_bytes()).hexdigest(),flush=True)
```
