```python
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import shutil
import subprocess

source = r'''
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
int at(U x,int i){return (x>>(4*i))&15;}
U sw(U x,int i,int j){U d=at(x,i)^at(x,j);return x^(d<<(4*i))^(d<<(4*j));}
U prod(U a,U b){U z=0;for(int i=0;i<16;++i)z|=U(at(b,at(a,i)))<<(4*i);return z;}
U hash64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
double sec(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Map{
    vector<U> key;vector<int> val;size_t mask,n=0;
    Map(int bits):key(size_t(1)<<bits),val(size_t(1)<<bits),mask(key.size()-1){}
    size_t slot(U x)const{size_t i=hash64(x)&mask;while(val[i]&&key[i]!=x)i=(i+1)&mask;return i;}
    int get(U x)const{return val[slot(x)];}
    void put(U x,int id){size_t i=slot(x);assert(!val[i]&&n<mask*0.9);key[i]=x;val[i]=id;++n;}
    void del(U x){size_t h=slot(x);assert(val[h]);for(size_t j=(h+1)&mask;val[j];j=(j+1)&mask){
        size_t k=hash64(key[j])&mask;
        if(((j-k)&mask)>=((j-h)&mask)){key[h]=key[j];val[h]=val[j];h=j;}
    }val[h]=0;--n;}
};
struct Star{array<uint16_t,16> adj{};int d=0;};
struct Link{int h;uint8_t a,b;};
struct Center{U x=0;int age=0;vector<int> hit;};
struct Opt{int key;U x;};
struct Move{int key;U x;vector<int> victims,hits;};
vector<pair<int,int>> T;
int disj(pair<int,int> x,pair<int,int> y){
    return x.first!=y.first&&x.first!=y.second&&x.second!=y.first&&x.second!=y.second;
}
bool partition_small(const pair<int,int>* e,int mask){
    if(!mask)return true;
    int a=__builtin_ctz((unsigned)mask);mask^=1<<a;
    for(int bits=mask;bits;bits&=bits-1){
        int b=__builtin_ctz((unsigned)bits);
        if(disj(e[a],e[b])){
            if(partition_small(e,mask^(1<<b)))return true;
        }else{
            int u=e[a].first^e[a].second^e[b].first^e[b].second;
            for(int tail=mask&~((2<<b)-1);tail;tail&=tail-1){
                int c=__builtin_ctz((unsigned)tail);
                if((e[c].first^e[c].second)==u&&!disj(e[c],e[a])&&!disj(e[c],e[b])&&
                   partition_small(e,mask^(1<<b)^(1<<c)))return true;
            }
        }
    }
    return false;
}
bool viable(const Star& s){
    if(s.d==0)return true;
    if(s.d==1)return false;
    if(s.d<=6){
        pair<int,int> edges[6];int n=0;
        for(int i=0;i<16;++i)for(unsigned b=s.adj[i]&~((2u<<i)-1);b;b&=b-1)
            edges[n++]={i,__builtin_ctz(b)};
        assert(n==s.d);return partition_small(edges,(1<<n)-1);
    }
    if(!(s.d&1)||s.d>64)return true;
    for(int i=0;i<16;++i)for(unsigned b=s.adj[i]&~((2u<<i)-1);b;b&=b-1)
        if(s.adj[i]&s.adj[__builtin_ctz(b)])return true;
    return false;
}
int main(int argc,char**argv){
    assert(argc==4);
    int branch=stoi(argv[1]);double begin=sec(),end=begin+stod(argv[2]);
    mt19937 rng(170000+branch);
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j)T.emplace_back(i,j);
    U p=I,pi=I;
    vector<vector<int>> cycles=branch==5?vector<vector<int>>{{0,1,2,3,4}}:vector<vector<int>>{{0,1,2,3},{4,5}};
    for(auto cy:cycles)for(int k=0;k<(int)cy.size();++k){
        int a=cy[k],b=cy[(k+1)%cy.size()];
        p=(p&~(15ULL<<(4*a)))|(U(b)<<(4*a));pi=(pi&~(15ULL<<(4*b)))|(U(a)<<(4*b));
    }
    Map rows(20),mids(15),occ(24);
    vector<U> row={0},mid={0};vector<int> side={0};
    for(int s=0;s<2;++s)for(int b=1;b<16;++b)for(int d=b+1;d<16;++d)
      for(int a=0;a<b;++a)for(int h=0;h<d;++h){
        U z=sw(sw(I,a,b),h,d),v=s?prod(z,p):z;
        if(!mids.get(v)){mids.put(v,mid.size());mid.push_back(v);}
        for(int f=d+1;f<16;++f)for(int e=0;e<f;++e){
            U q=sw(z,e,f),g=s?prod(q,p):q;
            int k=rows.get(g);
            if(!k){k=row.size();rows.put(g,k);row.push_back(g);side.push_back(0);}
            assert(!(side[k]&(1<<s)));side[k]|=1<<s;
        }
    }
    int N=row.size()-1,H=mid.size()-1;
    assert(N==(branch==5?434560:435402));
    vector<vector<Link>> links(N+1);vector<Star> stars(H+1);
    for(int h=1;h<=H;++h)for(auto [i,j]:T){
        int r=rows.get(sw(mid[h],i,j));if(!r)continue;
        links[r].push_back({h,(uint8_t)i,(uint8_t)j});
        stars[h].adj[i]|=1<<j;stars[h].adj[j]|=1<<i;++stars[h].d;
    }
    vector<int> touched,stamp(H+1),who(N+1),spare;
    int tick=0,covered=0;long guard_checks=0,guard_rejects=0;
    vector<Center> cen(1);
    auto toggle=[&](int r,int sign){
        for(auto [h,i,j]:links[r]){
            if(stamp[h]!=tick){stamp[h]=tick;touched.push_back(h);}
            Star& s=stars[h];s.d+=sign;s.adj[i]^=1<<j;s.adj[j]^=1<<i;
        }
    };
    auto hits=[&](U x){vector<int> v;
        for(auto [i,j]:T){int r=rows.get(sw(x,i,j));if(r)v.push_back(r);}return v;};
    auto insert=[&](U x,const vector<int>& hit,int age){
        int id;if(spare.empty()){id=cen.size();cen.emplace_back();}
        else{id=spare.back();spare.pop_back();}
        cen[id]={x,age,hit};
        for(auto [i,j]:T)occ.put(sw(x,i,j),id);
        for(int r:hit){assert(!who[r]);who[r]=id;}
        covered+=hit.size();
    };
    auto erase=[&](int id){assert(id>2&&cen[id].x);
        for(auto [i,j]:T)occ.del(sw(cen[id].x,i,j));
        for(int r:cen[id].hit){assert(who[r]==id);who[r]=0;}
        covered-=cen[id].hit.size();cen[id].x=0;spare.push_back(id);
    };
    for(U x:{I,p}){auto v=hits(x);++tick;touched.clear();
        for(int r:v)toggle(r,-1);insert(x,v,-1000000);}
    // Every mandatory noncenter h at distance two from a pin needs its 120
    // incident transpositions partitioned into triangles or disjoint pairs.
    // Residual odd size forces a triangle; up to six edges, test all partitions.
    for(int h=1;h<=H;++h)assert(viable(stars[h]));
    auto guarded=[&](const vector<int>& v,const vector<int>& victims){
        ++tick;touched.clear();
        for(int id:victims)for(int r:cen[id].hit)toggle(r,1);
        for(int r:v)toggle(r,-1);
        bool ok=true;++guard_checks;
        for(int h:touched)if(!viable(stars[h])){ok=false;break;}
        if(!ok){
            for(int r:v)toggle(r,1);
            for(int id:victims)for(int r:cen[id].hit)toggle(r,-1);
            ++guard_rejects;
        }
        return ok;
    };
    auto options=[&](int r,Opt* o){
        int cl[2][16],sz[2][16]={},cuts[2]={},n=0;
        for(int s=0;s<2;++s)if(side[r]&(1<<s)){
            fill(cl[s],cl[s]+16,-1);U q=s?prod(row[r],pi):row[r];
            for(int i=0;i<16;++i)if(cl[s][i]<0){
                int j=i;do{cl[s][j]=i;++sz[s][i];j=at(q,j);}while(i!=j);
                cuts[s]+=sz[s][i]*(sz[s][i]-1)/2;
            }
        }
        for(auto [i,j]:T){int score=0;bool ok=true;
            for(int s=0;s<2;++s)if(side[r]&(1<<s)){
                int a=cl[s][i],b=cl[s][j];if(a==b){ok=false;break;}
                score+=cuts[s]+sz[s][a]*sz[s][b];
            }
            if(ok)o[n++]={score*65536+int(rng()&65535),sw(row[r],i,j)};
        }
        sort(o,o+n,[](auto a,auto b){return a.key>b.key;});return n;
    };
    vector<int> order(N);iota(order.begin(),order.end(),1);shuffle(order.begin(),order.end(),rng);
    stable_sort(order.begin(),order.end(),[&](int a,int b){
        return make_pair(side[a]==3,links[a].size())>make_pair(side[b]==3,links[b].size());});
    Opt opts[120];vector<int> none;
    for(int r:order)if(!who[r]){
        int n=options(r,opts);
        for(int k=0;k<n;++k){U x=opts[k].x;bool free=true;
            for(auto [i,j]:T)if(occ.get(sw(x,i,j))){free=false;break;}
            if(free){auto v=hits(x);if(guarded(v,none)){insert(x,v,-1000000);break;}}
        }
    }
    cout<<"full shell branch="<<branch<<" rows="<<N<<" midpoints="<<H<<" greedy-hits="<<covered
        <<" guard-rejections/checks="<<guard_rejects<<"/"<<guard_checks<<" seconds="<<sec()-begin<<endl;
    int tries=0,moves=0,ejections=0,greedyhits=covered;
    while(covered<N&&sec()<end){
        int r;do{r=1+rng()%N;}while(who[r]);
        int n=options(r,opts);vector<Move> moveset;
        for(int k=0;k<n;++k){
            U x=opts[k].x;int ids[120],nv=0,loss=0;bool ok=true;
            // Each compatible center has transposition length four from
            // any pin whose length-three row it covers, hence <=10 hits
            // per shell. A length-two center conflicts with that pin.
            for(auto [i,j]:T){
                int id=occ.get(sw(x,i,j));if(!id)continue;
                if(id<=2||tries-cen[id].age<70){ok=false;break;}
                if(find(ids,ids+nv,id)==ids+nv){
                    ids[nv++]=id;loss+=cen[id].hit.size();if(loss>20){ok=false;break;}
                }
            }
            if(!ok)continue;auto v=hits(x);int delta=int(v.size())-loss;
            if(delta<0)continue;
            moveset.push_back({delta*4096-nv*64+int(rng()&63),x,vector<int>(ids,ids+nv),move(v)});
        }
        sort(moveset.begin(),moveset.end(),[](const auto& a,const auto& b){return a.key>b.key;});
        for(auto& m:moveset)if(guarded(m.hits,m.victims)){
            for(int id:m.victims)erase(id);
            insert(m.x,m.hits,tries);ejections+=m.victims.size();++moves;break;
        }
        ++tries;
    }
    vector<U> selected,odd;
    for(const auto& c:cen)if(c.x)selected.push_back(c.x);
    assert(selected[0]==I&&selected[1]==p);
    odd.reserve(120*selected.size());
    for(U x:selected){int mask=0,par=0;
        for(int i=0;i<16;++i){mask|=1<<at(x,i);for(int j=0;j<i;++j)par^=at(x,j)>at(x,i);}
        assert(mask==65535&&!par);
        for(auto [a,b]:T){U clear=~((15ULL<<(4*a))|(15ULL<<(4*b)));
            odd.push_back((x&clear)|(U(at(x,a))<<(4*b))|(U(at(x,b))<<(4*a)));}
    }
    sort(odd.begin(),odd.end());assert(adjacent_find(odd.begin(),odd.end())==odd.end());
    int hits1=0,hits2=0,total=0;
    for(int r=1;r<=N;++r)if(binary_search(odd.begin(),odd.end(),row[r])){
        ++total;hits1+=bool(side[r]&1);hits2+=bool(side[r]&2);}
    assert(total==covered&&covered>=greedyhits);
    // Rebuild every residual midpoint graph directly, including odd
    // neighbors outside the row table, before accepting the guard statistics.
    int small=0,oddstars=0;
    for(int h=1;h<=H;++h){Star s;
        for(auto [i,j]:T)if(!occ.get(sw(mid[h],i,j))){++s.d;s.adj[i]|=1<<j;s.adj[j]|=1<<i;}
        assert(s.d==stars[h].d&&s.adj==stars[h].adj&&viable(s));small+=s.d<=6;oddstars+=s.d%2;}
    cout<<"CERTIFIED branch="<<branch<<" trials="<<tries<<" moves="<<moves<<" ejected="<<ejections
        <<" covered="<<total<<"/"<<N<<" per-pin="<<hits1<<","<<hits2<<"/218400"
        <<" centers="<<selected.size()<<" distinct-odd="<<odd.size()
        <<" stars-with-at-most-six-remaining="<<small<<" odd-residual-stars="<<oddstars<<endl;
    sort(selected.begin(),selected.end());ofstream f(argv[3],ios::binary);
    for(U x:selected)for(int j=0;j<16;++j)f.put(at(x,j));f.close();assert(f.good());
}
'''
with TemporaryDirectory(prefix="s16-fullshell-") as tmp:
    wd=Path(tmp)
    (wd/"x.cpp").write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(wd/"x.cpp"),"-o",str(wd/"x")],check=True)
    for branch in (5,42):
        cert=wd/f"cert-{branch}"
        subprocess.run([str(wd/"x"),str(branch),"124",str(cert)],check=True)
        print("direct16 SHA256", hashlib.sha256(cert.read_bytes()).hexdigest(),flush=True)
```
