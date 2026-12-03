```python
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
from hashlib import sha256
import shutil
import subprocess

# Reverse the freezing order from turn 6: solve the deep windows jointly
# first. Use a small right action only to construct patches, never to infer
# unrestricted UNSAT. Expand and verify every selected orbit literally.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
using P=pair<int,int>;
const U I=0xfedcba9876543210ULL;
int at(U x,int i){return (x>>(4*i))&15;}
U setat(U x,int i,int a){return (x&~(15ULL<<(4*i)))|(U(a)<<(4*i));}
U sw(U x,int i,int j){U d=at(x,i)^at(x,j);return x^(d<<(4*i))^(d<<(4*j));}
U prod(U a,U b){U z=0;for(int i=0;i<16;++i)z|=U(at(b,at(a,i)))<<(4*i);return z;}
int dist(U x,U y){int n=0;for(int i=0;i<16;++i)n+=at(x,i)!=at(y,i);return n;}
int par(U x){int v=0;for(int j=0;j<16;++j)for(int i=0;i<j;++i)v^=at(x,i)>at(x,j);return v;}
U hash64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
double sec(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
struct Map{
    vector<U> key;vector<int> val;size_t mask,n=0;
    Map(int bits):key(1u<<bits),val(key.size()),mask(key.size()-1){}
    size_t slot(U x)const{size_t i=hash64(x)&mask;while(key[i]&&key[i]!=x)i=(i+1)&mask;return i;}
    int get(U x)const{return val[slot(x)];}
    bool put(U x,int id){
        if(10*n>7*(mask+1)){
            Map other(__builtin_ctzll(mask+1)+1);
            for(size_t j=0;j<=mask;++j)if(key[j])other.put(key[j],val[j]);
            swap(*this,other);
        }
        size_t i=slot(x);if(key[i])return false;key[i]=x;val[i]=id;++n;return true;
    }
};
vector<U> group;
vector<array<unsigned char,256>> lut;
int selector[7][7];
U applyh(U x,int h){
    if(!h)return x;
    const auto& t=lut[h];U y=0;
    for(int k=0;k<8;++k)y|=U(t[(x>>(8*k))&255])<<(8*k);
    return y;
}
U canon(U x){
    int a=-1;
    for(int i=0;i<16;++i){int u=at(x,i);if(u>=7)continue;
        if(a>=0)return applyh(x,selector[a][u]);a=u;}
    abort();
}
void makegroup(U p){
    // Affine maps z -> a*z+b of F7, a in {1,2,4}; try translations
    // alone if every conjugate of the order-21 group conflicts with p.
    for(int size:{21,7}){
        vector<int> v={0,1,2,3,4,5,6};
        do{
            vector<U> g;
            for(int a:{1,2,4})for(int b=0;b<7;++b){
                if(size==7&&a!=1)continue;
                U h=I;for(int j=0;j<7;++j)h=setat(h,v[j],v[(a*j+b)%7]);
                assert(!par(h)&&(h==I||dist(I,h)>=5));g.push_back(h);
            }
            if(any_of(g.begin(),g.end(),[&](U h){return dist(p,h)<5;}))continue;
            group=g;break;
        }while(next_permutation(v.begin(),v.end()));
        if(!group.empty())break;
    }
    assert(!group.empty()&&group[0]==I);
    lut.resize(group.size());
    for(int h=0;h<(int)group.size();++h)for(int i=0;i<256;++i)
        lut[h][i]=at(group[h],i&15)+16*at(group[h],i>>4);
    for(int a=0;a<7;++a)for(int b=0;b<7;++b)if(a!=b){
        int best=100,id=-1;
        for(int h=0;h<(int)group.size();++h){
            int s=7*at(group[h],a)+at(group[h],b);
            if(s<best){best=s;id=h;}
        }
        selector[a][b]=id;
    }
    for(U h:group){assert(canon(h)==canon(I));assert(canon(prod(p,h))==canon(p));}
}
struct R{int a,b,c,d;bool tri;};
struct Edge{int j,t;};
int main(int argc,char**argv){
    assert(argc==5);
    int branch=stoi(argv[1]),stage=stoi(argv[2]),m=stage?11:9;
    mt19937 rng(190000+100*stage+branch);
    U p=I;vector<vector<int>> cycles=branch==5?vector<vector<int>>{{0,1,2,3,4}}:vector<vector<int>>{{0,1,2,3},{4,5}};
    for(auto cy:cycles)for(int j=0;j<(int)cy.size();++j)p=setat(p,cy[j],cy[(j+1)%cy.size()]);
    makegroup(p);
    vector<P> T,ti,priv;
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j){T.emplace_back(i,j);if(j<m)ti.emplace_back(i,j);}
    for(int a=m;a<16;++a)for(int i=0;i<m;++i)priv.emplace_back(i,a);
    for(int a=m;a<16;++a)for(int b=a+1;b<16;++b)priv.emplace_back(a,b);
    int K=priv.size();
    vector<U> requested,row,inside;
    Map rows(16),evens(15);
    auto listrow=[&](U x){requested.push_back(x);U y=canon(x);if(rows.put(y,row.size()+1))row.push_back(y);};
    for(int w=0;w<=(stage!=0);++w){
        vector<int> W={0,1,2,3,4,5,6,7+2*w,8+2*w},v=W;
        do{
            U x=I;for(int i=0;i<9;++i)x=setat(x,W[i],v[i]);
            if(par(x))listrow(x);else{U y=canon(x);if(evens.put(y,1))inside.push_back(y);}
        }while(next_permutation(v.begin(),v.end()));
    }
    auto shell=[&](int lim,auto cb){
        for(int b=1;b<lim;++b)for(int d=b+1;d<lim;++d)for(int f=d+1;f<lim;++f)
        for(int a=0;a<b;++a)for(int c=0;c<d;++c)for(int e=0;e<f;++e)
            cb(sw(sw(sw(I,a,b),c,d),e,f));
    };
    if(stage==2)shell(m,[&](U q){listrow(q);listrow(prod(q,p));});
    sort(requested.begin(),requested.end());requested.erase(unique(requested.begin(),requested.end()),requested.end());
    if(stage<2)assert(requested.size()==(stage?360360:181440));
    cout<<"branch="<<branch<<" stage="<<stage<<" H="<<group.size()<<" requested="<<requested.size()
        <<" orbit-closure="<<row.size()*group.size()<<endl;

    Map occ(19);
    vector<U> reps;
    auto insert=[&](U x){
        for(auto [i,j]:ti){bool fresh=occ.put(canon(sw(x,i,j)),1);assert(fresh);}
        reps.push_back(x);
    };
    auto avail=[&](U x){for(auto [i,j]:ti)if(occ.get(canon(sw(x,i,j))))return false;return true;};
    insert(canon(I));insert(canon(p));
    shuffle(inside.begin(),inside.end(),rng);
    // Centers supported in the common seven-point intersection have
    // neighbors in both windows.
    stable_sort(inside.begin(),inside.end(),[](U x,U y){
        auto common=[](U z){for(int i=7;i<16;++i)if(at(z,i)!=i)return false;return true;};
        return common(x)>common(y);
    });
    for(U x:inside)if(avail(x))insert(x);
    vector<int> order(row.size());iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
    for(int r:order)if(!occ.get(row[r])){
        int best=-1;U choice=0;
        for(auto [i,j]:ti){
            U x=sw(row[r],i,j);if(!avail(x))continue;
            int k=0;for(auto [a,b]:ti)k+=bool(rows.get(canon(sw(x,a,b))));
            int score=256*k+int(rng()&255);
            if(score>best){best=score;choice=x;}
        }
        if(choice)insert(canon(choice));
    }
    vector<U> rem;Map resid(16);
    for(U r:row)if(!occ.get(r)){rem.push_back(r);bool fresh=resid.put(r,rem.size());assert(fresh);}
    int n=rem.size(),ncore=reps.size();
    vector<R> rel;
    for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k){
        rel.push_back({i,j,j,k,true});rel.push_back({i,j,i,k,true});
        for(int l=k+1;l<m;++l){rel.push_back({i,j,k,l,false});rel.push_back({i,k,j,l,false});rel.push_back({i,l,j,k,false});}
    }
    vector<array<int8_t,2>> extra(rel.size()*K,{-1,-1});
    for(int t=0;t<(int)rel.size();++t){auto [a,b,c,d,tr]=rel[t];
        for(int s=0;s<(16-m)*m;s+=m){
            if(tr){extra[t*K+s+a]={(int8_t)(s+b),(int8_t)(s+d)};extra[t*K+s+b]={(int8_t)(s+a),(int8_t)(s+d)};
                extra[t*K+s+d]={(int8_t)(s+a),(int8_t)(s+b)};}
            else{extra[t*K+s+a][0]=s+b;extra[t*K+s+b][0]=s+a;
                extra[t*K+s+c][0]=s+d;extra[t*K+s+d][0]=s+c;}
        }
    }
    vector<int> start(n+1);vector<Edge> edge;
    for(int i=0;i<n;++i){start[i]=edge.size();
        for(int t=0;t<(int)rel.size();++t){auto [a,b,c,d,tr]=rel[t];
            int j=resid.get(canon(sw(sw(rem[i],a,b),c,d)))-1;
            if(j>=0){assert(i!=j);edge.push_back({j,t});}
        }
    }
    start[n]=edge.size();
    cout<<"interior-orbits="<<ncore<<" residual-orbits="<<n<<" private-labels="<<K<<" conflict-relations="<<edge.size()/2<<endl;
    vector<int16_t> cost(size_t(n)*K);
    vector<int> col(n,-1),sat(n);
    auto edit=[&](int v,int z,int dg){
        for(int h=start[v];h<start[v+1];++h){
            auto [w,t]=edge[h];auto a=&cost[size_t(w)*K];
            auto bump=[&](int k){int was=a[k];a[k]+=dg;assert(a[k]>=0);sat[w]+=(a[k]!=0)-(was!=0);};
            bump(z);for(int k:extra[t*K+z])if(k>=0)bump(k);
        }
    };
    vector<int> ord(n);iota(ord.begin(),ord.end(),0);shuffle(ord.begin(),ord.end(),rng);
    // Saturation-guided greedy coloring; the scan is on orbit variables,
    // not on the hundreds of thousands of individual requested rows.
    int conflicts=0;
    for(int k=0;k<n;++k){
        int ix=k;for(int j=k+1;j<n;++j)if(sat[ord[j]]>sat[ord[ix]])ix=j;
        swap(ord[k],ord[ix]);int v=ord[k],best=INT32_MAX,z=-1;
        for(int c=0;c<K;++c){int s=65536*cost[size_t(v)*K+c]+int(rng()&65535);
            if(s<best){best=s;z=c;}}
        conflicts+=cost[size_t(v)*K+z];col[v]=z;edit(v,z,1);
    }
    int init=conflicts,best=conflicts,btcalls=0,solvedblocks=0,steps=0;
    vector<int> saved=col;
    double end=sec()+stod(argv[3]);
    while(conflicts&&sec()<end){
        vector<int> bad;
        for(int v=0;v<n;++v)if(cost[size_t(v)*K+col[v]])bad.push_back(v);
        assert(!bad.empty());
        // Unassign a conflicting variable and all blockers of one of
        // its cheap alternative colors. Exact bounded backtracking on
        // that block, with everything else fixed; failure is not UNSAT.
        int v=bad[rng()%bad.size()],z0=col[v],alternative=-1,score=INT32_MAX;
        for(int c=0;c<K;++c)if(c!=z0){int s=65536*cost[size_t(v)*K+c]+int(rng()&65535);
            if(s<score){score=s;alternative=c;}}
        vector<int> block={v};
        for(int h=start[v];h<start[v+1];++h){auto [w,t]=edge[h];auto e=extra[t*K+alternative];
            if(col[w]==alternative||col[w]==e[0]||col[w]==e[1])block.push_back(w);}
        sort(block.begin(),block.end());block.erase(unique(block.begin(),block.end()),block.end());
        int before=conflicts;vector<int> old;
        for(int w:block){int c=col[w];old.push_back(c);conflicts-=cost[size_t(w)*K+c];edit(w,c,-1);col[w]=-1;}
        int nodes=0;
        function<bool()> dfs=[&](){
            ++btcalls;if(++nodes>130)return false;
            int w=-1;for(int j:block)if(col[j]<0&&(w<0||sat[j]>sat[w]))w=j;
            if(w<0)return true;
            int offset=rng()%K;
            for(int k=0;k<K;++k){int c=(offset+k)%K;if(cost[size_t(w)*K+c])continue;
                col[w]=c;edit(w,c,1);if(dfs())return true;edit(w,c,-1);col[w]=-1;
                if(nodes>130)break;}
            return false;
        };
        if(dfs()){++solvedblocks;}
        else{
            for(size_t j=0;j<block.size();++j){int w=block[j],c=old[j];conflicts+=cost[size_t(w)*K+c];col[w]=c;edit(w,c,1);}
            assert(before==conflicts);
            int c=alternative;
            if((rng()&7)==0)c=rng()%K;
            conflicts+=cost[size_t(v)*K+c]-cost[size_t(v)*K+z0];
            edit(v,z0,-1);col[v]=c;edit(v,c,1);
        }
        ++steps;if(conflicts<best){best=conflicts;saved=col;}
    }
    vector<char> kept(n);
    for(int v:ord){int c=saved[v];bool ok=true;
        for(int h=start[v];h<start[v+1];++h){auto [w,t]=edge[h];if(!kept[w])continue;
            auto e=extra[t*K+c];if(saved[w]==c||saved[w]==e[0]||saved[w]==e[1]){ok=false;break;}}
        if(ok){kept[v]=1;auto [i,j]=priv[c];reps.push_back(sw(rem[v],i,j));}
    }
    vector<Edge>().swap(edge);
    cout<<"initial/best conflicts="<<init<<"/"<<best<<" repair-steps="<<steps<<" dfs-nodes="<<btcalls
        <<" solved-blocks="<<solvedblocks<<" dropped-orbits="<<n-count(kept.begin(),kept.end(),1)<<endl;
    vector<U> centers,odd;
    centers.reserve(reps.size()*group.size());
    for(U x:reps)for(U h:group)centers.push_back(prod(x,h));
    sort(centers.begin(),centers.end());assert(adjacent_find(centers.begin(),centers.end())==centers.end());
    assert(binary_search(centers.begin(),centers.end(),I)&&binary_search(centers.begin(),centers.end(),p));
    odd.reserve(120*centers.size());
    for(U x:centers){
        int mask=0;for(int i=0;i<16;++i)mask|=1<<at(x,i);assert(mask==65535&&!par(x));
        for(auto [i,j]:T)odd.push_back(setat(setat(x,i,at(x,j)),j,at(x,i)));
    }
    sort(odd.begin(),odd.end());assert(adjacent_find(odd.begin(),odd.end())==odd.end());
    auto covered=[&](U y){return binary_search(odd.begin(),odd.end(),y);};
    int hits=0,win[2]={},clhits=0;
    for(U y:requested){
        bool ok=covered(y);hits+=ok;
        for(int w=0;w<2;++w){bool in=true;for(int j=7;j<16;++j)
            if(j!=7+2*w&&j!=8+2*w&&at(y,j)!=j)in=false;
            win[w]+=in&&ok;}
    }
    for(U y:row)clhits+=covered(y);
    assert(clhits==(int)row.size()-n+count(kept.begin(),kept.end(),1));
    if(!best)assert(hits==(int)requested.size());
    int per[2]={};vector<U> probe;
    shell(16,[&](U q){for(int s=0;s<2;++s){U r=s?prod(q,p):q;
        if(covered(r))++per[s];else if(probe.size()<2400)probe.push_back(r);}});
    cout<<"CERTIFIED joint="<<hits<<"/"<<requested.size()<<" S9-window-hits="<<win[0]<<","<<win[1]
        <<" full-shell-hits="<<per[0]<<","<<per[1]<<" centers="<<centers.size()<<" distinct-odd="<<odd.size()<<endl;
    // Try to exhibit an explicit nonextension certificate for this patch:
    // an uncovered row and actual selected centers blocking all 120 choices.
    bool found=false;int tested=0;
    for(U r:probe){
        ++tested;vector<U> blockers;bool dead=true;
        for(auto [a,b]:T){U x=sw(r,a,b),f=0;
            for(auto [i,j]:T){U y=sw(x,i,j);if(!covered(y))continue;
                for(auto [c,d]:T){U z=sw(y,c,d);if(binary_search(centers.begin(),centers.end(),z)){f=z;break;}}
                assert(f&&dist(f,x)<=4);break;}
            if(!f){dead=false;break;}blockers.push_back(f);
        }
        if(!dead)continue;
        sort(blockers.begin(),blockers.end());blockers.erase(unique(blockers.begin(),blockers.end()),blockers.end());
        for(int k=(int)blockers.size()-1;k>=0;--k){
            bool redundant=true;
            for(auto [i,j]:T){U x=sw(r,i,j);bool blocked=false;
                for(int l=0;l<(int)blockers.size();++l)if(l!=k&&dist(blockers[l],x)<=4){blocked=true;break;}
                if(!blocked){redundant=false;break;}}
            if(redundant)blockers.erase(blockers.begin()+k);
        }
        for(auto [i,j]:T){U x=sw(r,i,j);assert(any_of(blockers.begin(),blockers.end(),
            [&](U f){return dist(x,f)>0&&dist(x,f)<=4;}));}
        cout<<"FROZEN obstruction packed direct images (point 0 in LOW nibble): row="<<hex<<r<<" blockers=";
        for(U f:blockers)cout<<f<<",";cout<<dec<<" count="<<blockers.size()<<endl;
        found=true;break;
    }
    if(!found)cout<<"no blocked row in "<<tested<<" tested uncovered full-shell rows"<<endl;
    ofstream out(argv[4],ios::binary);for(U x:centers)for(int i=0;i<16;++i)out.put(at(x,i));out.close();assert(out.good());
}
'''
with TemporaryDirectory(prefix="s16-joined-orbits-") as tmp:
    wd=Path(tmp)
    (wd/"x.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(wd/"x.cpp"),"-o",str(wd/"x")],check=True)
    start=monotonic()
    for stage,cap,repair in ((0,25,4),(1,50,10),(2,65,13)):
        for branch in (5,42):
            left=284-(monotonic()-start)
            if left<12:
                break
            cert=wd/f"cert-{stage}-{branch}"
            try:
                subprocess.run([str(wd/"x"),str(branch),str(stage),str(repair),str(cert)],
                               timeout=min(left,cap),check=True)
            except subprocess.TimeoutExpired:
                print("time limit, not UNSAT",stage,branch,flush=True)
            if cert.is_file():
                print("direct16 SHA256",sha256(cert.read_bytes()).hexdigest(),flush=True)
```
