```python
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import shutil
import subprocess

# First solve the two fourteen-point length-three windows. Freeze that
# labeled patch, then request EVERY odd row in two overlapping S9s,
# including the length-five and length-seven shells about both pins.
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
int at(U x,int i){return (x>>(4*i))&15;}
U sw(U x,int i,int j){U d=at(x,i)^at(x,j);return x^(d<<(4*i))^(d<<(4*j));}
U prod(U a,U b){U z=0;for(int i=0;i<16;++i)z|=U(at(b,at(a,i)))<<(4*i);return z;}
U hash64(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
double sec(){return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();}
int length(U x){int mask=0,k=0;for(int i=0;i<16;++i)if(!(mask&(1<<i))){
    ++k;int j=i;do{mask|=1<<j;j=at(x,j);}while(j!=i);}return 16-k;}
struct Map{
    vector<U> key;vector<int> val;size_t mask;
    Map(int bits):key(1u<<bits),val(key.size()),mask(key.size()-1){}
    size_t slot(U x)const{size_t i=hash64(x)&mask;while(key[i]&&key[i]!=x)i=(i+1)&mask;return i;}
    int get(U x)const{return val[slot(x)];}
    void put(U x,int id){size_t i=slot(x);assert(!key[i]);key[i]=x;val[i]=id;}
};
struct Occ{
    vector<U> tab;size_t mask,n=0;
    Occ():tab(1u<<23),mask(tab.size()-1){}
    size_t slot(U x)const{size_t i=hash64(x)&mask;while(tab[i]&&tab[i]!=x)i=(i+1)&mask;return i;}
    bool has(U x)const{return tab[slot(x)]!=0;}
    void put(U x){
        if(10*n>7*tab.size()){
            vector<U> old;old.swap(tab);tab.resize(2*old.size());mask=tab.size()-1;
            for(U k:old)if(k)tab[slot(k)]=k;
        }
        size_t i=slot(x);assert(!tab[i]);tab[i]=x;++n;
    }
};
using Pair=pair<int,int>;
vector<Pair> T;
vector<U> centers;
Occ occ;
void add(U x){for(auto [i,j]:T)occ.put(sw(x,i,j));centers.push_back(x);}
bool available(U x){for(auto [i,j]:T)if(occ.has(sw(x,i,j)))return false;return true;}
struct Rel{int a,b,c,d;bool tri;};
struct Edge{int j,t;};
struct Stage{
    vector<int> W,X;
    vector<Pair> in,priv;
    vector<U> row={0},mid,allEven;
    Map ids;
    vector<vector<int>> thru;
    vector<int> load;
    bool shell;
    Stage(vector<int> W,U p,bool shell):W(W),ids(19),shell(shell){
        int m=W.size();
        for(int i=0;i<16;++i)if(find(W.begin(),W.end(),i)==W.end())X.push_back(i);
        for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)in.emplace_back(W[i],W[j]);
        for(int a:X)for(int i:W)priv.emplace_back(i,a);
        for(int a:X)for(int b:X)if(a<b)priv.emplace_back(a,b);
        auto record=[&](U x){if(!ids.get(x)){ids.put(x,row.size());row.push_back(x);}};
        if(shell){
            for(U pin:{I,p})for(int b=1;b<m;++b)for(int d=b+1;d<m;++d)
            for(int a=0;a<b;++a)for(int h=0;h<d;++h){
                U z=sw(sw(I,W[a],W[b]),W[h],W[d]);mid.push_back(prod(z,pin));
                for(int f=d+1;f<m;++f)for(int e=0;e<f;++e)
                    record(prod(sw(z,W[e],W[f]),pin));
            }
            sort(mid.begin(),mid.end());mid.erase(unique(mid.begin(),mid.end()),mid.end());
            thru.resize(row.size());load.resize(mid.size());
            for(int h=0;h<(int)mid.size();++h)for(auto [i,j]:in){
                int r=ids.get(sw(mid[h],i,j));if(r){thru[r].push_back(h);load[h]+=!occ.has(row[r]);}
            }
        }else{
            vector<int> a=W;
            do{
                U x=I;for(int i=0;i<m;++i)x=(x&~(15ULL<<(4*W[i])))|(U(a[i])<<(4*W[i]));
                if(length(x)%2)record(x);else allEven.push_back(x);
            }while(next_permutation(a.begin(),a.end()));
            assert(row.size()==181441 && allEven.size()==181440);
        }
    }
    void interior(mt19937& rng){
        if(!shell){
            shuffle(allEven.begin(),allEven.end(),rng);
            for(U x:allEven){
                bool ok=true;for(auto [i,j]:in)if(occ.has(sw(x,i,j))){ok=false;break;}
                if(ok&&available(x))add(x);
            }
            return;
        }
        vector<int> order(row.size()-1);iota(order.begin(),order.end(),1);shuffle(order.begin(),order.end(),rng);
        stable_sort(order.begin(),order.end(),[&](int a,int b){return thru[a].size()>thru[b].size();});
        for(int r:order)if(!occ.has(row[r])){
            int best=-1;U choice=0;
            for(auto [i,j]:in){
                U x=sw(row[r],i,j);bool ok=true;
                for(auto [a,b]:in)if(occ.has(sw(x,a,b))){ok=false;break;}
                if(!ok)continue;
                int score=0;for(auto [a,b]:in){
                    int s=ids.get(sw(x,a,b));if(!s)continue;
                    score+=120;for(int h:thru[s])score+=min(24,max(0,load[h]-24));
                }
                score=score*256+int(rng()&255);if(score>best){best=score;choice=x;}
            }
            if(choice){add(choice);for(auto [a,b]:in){
                int s=ids.get(sw(choice,a,b));if(s)for(int h:thru[s])--load[h];}}
        }
    }
    int finish(mt19937& rng,double repairSec){
        int m=W.size(),K=priv.size();
        vector<U> rem;Map resid(19);
        for(size_t r=1;r<row.size();++r)if(!occ.has(row[r])){rem.push_back(row[r]);resid.put(row[r],rem.size());}
        int n=rem.size();vector<Rel> rel;
        for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k){
            rel.push_back({i,j,j,k,true});rel.push_back({i,j,i,k,true});
            for(int l=k+1;l<m;++l){rel.push_back({i,j,k,l,false});rel.push_back({i,k,j,l,false});rel.push_back({i,l,j,k,false});}
        }
        vector<array<int8_t,2>> extra(rel.size()*K,{-1,-1});
        for(int t=0;t<(int)rel.size();++t){
            auto [a,b,c,d,tri]=rel[t];
            for(int k=0;k<(int)X.size();++k){int s=k*m;
                if(tri){
                    extra[t*K+s+a]={(int8_t)(s+b),(int8_t)(s+d)};
                    extra[t*K+s+b]={(int8_t)(s+a),(int8_t)(s+d)};
                    extra[t*K+s+d]={(int8_t)(s+a),(int8_t)(s+b)};
                }else{extra[t*K+s+a][0]=s+b;extra[t*K+s+b][0]=s+a;
                    extra[t*K+s+c][0]=s+d;extra[t*K+s+d][0]=s+c;}
            }
        }
        // CSR-style adjacency avoids a separate allocation for every edge.
        vector<int> start(n+1);vector<Edge> edge;
        for(int i=0;i<n;++i){
            start[i]=edge.size();
            for(int t=0;t<(int)rel.size();++t){
                auto [a,b,c,d,tri]=rel[t];
                int j=resid.get(sw(sw(rem[i],W[a],W[b]),W[c],W[d]))-1;
                if(j>=0)edge.push_back({j,t});
            }
        }
        start[n]=edge.size();
        vector<int> col(n,-1),order(n),bestcol(n,-1),cost(K),tie(K);
        vector<unsigned char> unary(size_t(n)*K); // 0 unknown, 1 allowed, 2 blocked by the frozen patch
        iota(order.begin(),order.end(),0);shuffle(order.begin(),order.end(),rng);
        stable_sort(order.begin(),order.end(),[&](int i,int j){return start[i+1]-start[i]>start[j+1]-start[j];});
        auto forbids=[&](int t,int z,int w){
            auto e=extra[t*K+z];return z==w||e[0]==w||e[1]==w;
        };
        auto choose=[&](int v){
            fill(cost.begin(),cost.end(),0);
            for(int h=start[v];h<start[v+1];++h){
                auto [j,t]=edge[h];int z=col[j];if(z<0)continue;
                ++cost[z];for(int w:extra[t*K+z])if(w>=0)++cost[w];
            }
            iota(tie.begin(),tie.end(),0);shuffle(tie.begin(),tie.end(),rng);
            stable_sort(tie.begin(),tie.end(),[&](int a,int b){return cost[a]<cost[b];});
            for(int z:tie){
                auto& b=unary[size_t(v)*K+z];
                if(!b){auto [a,c]=priv[z];b=(shell||available(sw(rem[v],a,c)))?1:2;}
                if(b==1)return z;
            }
            return -1;
        };
        vector<int> pending;int colored=0,dead=0;
        for(int v:order){int z=choose(v);
            if(z<0){++dead;continue;}
            if(cost[z])pending.push_back(v);else{col[v]=z;++colored;}
        }
        int best=colored;bestcol=col;
        cout<<" rows="<<row.size()-1<<" residual="<<n<<" private-labels="<<K<<" edges="<<edge.size()/2
            <<" initially-uncolored="<<n-colored<<" frozen-empty-domains="<<dead<<flush;
        double end=sec()+repairSec;int steps=0;
        while(!pending.empty()&&sec()<end){
            int k=rng()%pending.size(),v=pending[k];pending[k]=pending.back();pending.pop_back();
            assert(col[v]<0);
            int z=choose(v);assert(z>=0);
            for(int h=start[v];h<start[v+1];++h){
                auto [j,t]=edge[h];
                if(col[j]>=0&&forbids(t,z,col[j])){col[j]=-1;pending.push_back(j);--colored;}
            }
            col[v]=z;++colored;++steps;
            if(colored>best){best=colored;bestcol=col;}
        }
        vector<Edge>().swap(edge);
        for(int i=0;i<n;++i)if(bestcol[i]>=0){
            auto [a,b]=priv[bestcol[i]];add(sw(rem[i],a,b));
        }
        cout<<" repair-steps="<<steps<<" missing="<<n-best<<endl;
        return n-best;
    }
};
void certify(const vector<U>& requested,U p,const char* path){
    assert(centers[0]==I&&centers[1]==p);
    vector<U> v;v.reserve(120*centers.size());
    for(U x:centers){
        int mask=0,par=0;for(int i=0;i<16;++i){mask|=1<<at(x,i);for(int j=0;j<i;++j)par^=at(x,j)>at(x,i);}
        assert(mask==65535&&!par);
        for(auto [a,b]:T){U clear=~((15ULL<<(4*a))|(15ULL<<(4*b)));
            v.push_back((x&clear)|(U(at(x,a))<<(4*b))|(U(at(x,b))<<(4*a)));}
    }
    sort(v.begin(),v.end());assert(adjacent_find(v.begin(),v.end())==v.end()&&v.size()==occ.n);
    int hit=0;array<int,16> per{},tot{};
    for(U r:requested){
        int l=length(r);++tot[l];
        bool ok=binary_search(v.begin(),v.end(),r);assert(ok==occ.has(r));hit+=ok;per[l]+=ok;
    }
    cout<<"CERTIFIED joint="<<hit<<"/"<<requested.size()<<" centers="<<centers.size()
        <<" distinct-odd="<<v.size()<<" by-length-at-identity";
    for(int i=0;i<16;++i)if(tot[i])cout<<" "<<i<<":"<<per[i]<<"/"<<tot[i];
    cout<<endl;
    auto c=centers;sort(c.begin(),c.end());ofstream f(path,ios::binary);
    for(U x:c)for(int j=0;j<16;++j)f.put(at(x,j));f.close();assert(f.good());
}
int main(int argc,char**argv){
    int branch=stoi(argv[1]);mt19937 rng(180000+branch);
    for(int i=0;i<16;++i)for(int j=i+1;j<16;++j)T.emplace_back(i,j);
    U p=I;vector<vector<int>> cycles=branch==5?vector<vector<int>>{{0,1,2,3,4}}:vector<vector<int>>{{0,1,2,3},{4,5}};
    for(auto cy:cycles)for(int k=0;k<(int)cy.size();++k){
        int a=cy[k];p=(p&~(15ULL<<(4*a)))|(U(cy[(k+1)%cy.size()])<<(4*a));}
    add(I);add(p);vector<U> requested;
    vector<vector<int>> windows={{0,1,2,3,4,5,6,7,8,9,10,11,12,13},{0,1,2,3,4,5,6,7,8},{0,1,2,3,4,5,6,9,10}};
    for(int s=0;s<3;++s){
        Stage stage(windows[s],p,s==0);
        stage.interior(rng);
        cout<<"branch="<<branch<<" stage="<<s<<" frozen-interior-total="<<centers.size()<<flush;
        int missing=stage.finish(rng,s==0?11:6);
        requested.insert(requested.end(),stage.row.begin()+1,stage.row.end());
        sort(requested.begin(),requested.end());requested.erase(unique(requested.begin(),requested.end()),requested.end());
        certify(requested,p,argv[2]);
        if(s==0&&missing>100)break;
    }
}
'''
with TemporaryDirectory(prefix="s16-deeper-") as tmp:
    wd=Path(tmp)
    (wd/"x.cpp").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-O3", "-std=c++17",
                    str(wd/"x.cpp"), "-o", str(wd/"x")], check=True)
    for branch in (5,42):
        cert=wd/f"cert-{branch}"
        try:
            subprocess.run([str(wd/"x"), str(branch), str(cert)], check=True, timeout=139)
        except subprocess.TimeoutExpired:
            print("time limit; no infeasibility inference", branch, flush=True)
        if cert.is_file():
            print("last direct16 SHA256", hashlib.sha256(cert.read_bytes()).hexdigest(), flush=True)
```
