```python
from functools import cache
from pathlib import Path
import subprocess, tempfile

E=(1,1,1)
A=((2,0,-1),(0,2,-3),(-1,-1,2))
C=((2,-3,-1),(-1,2,-1),(-1,-3,2))
def step(B,v,i):
    a,b,c=B[i]; k=v[i]
    return v[0]-k*a,v[1]-k*b,v[2]-k*c
def prod(B,r):
    v=E
    for i in r: v=step(B,v,i)
    return v
def lifts(s):
    @cache
    def rec(v):
        if v==E: return {E:''}
        out={}
        for i,k in enumerate(v):
            if k<0:
                for p,r in rec(step(A,v,i)).items():
                    assert p[i]>0
                    out.setdefault(step(C,p,i),r+str(i))
        return out
    out=rec(prod(A,map(int,s))); rec.cache_clear()
    return out

h='01212'*9+'1'; x='212'+'012'*11
Hs=lifts(h); Xs=lifts(x)
# Put the already independently checked parent first, then use a stable order.
del Hs[prod(C,map(int,h))]
tops=[h]+sorted(Hs.values())
print("(6,3,6) long seed, all distinct lifted parents/bases:",len(tops),len(Xs),flush=True)
inp='\n'.join([f'{len(tops)} {len(Xs)}',*tops,*(' '.join(map(str,v)) for v in Xs)])+'\n'

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using P=array<int64_t,3>; using U=uint64_t;
const P E{1,1,1}, C[3]={{2,-3,-1},{-1,2,-1},{-1,-3,2}},
                   A[3]={{2,0,-1},{0,2,-3},{-1,-1,2}};
inline P step(P v,int i,const P* B=C){
    auto k=v[i]; return {v[0]-k*B[i][0],v[1]-k*B[i][1],v[2]-k*B[i][2]};
}
struct Hash{
    size_t operator()(const P& v)const{
        U h=U(v[0])*0x9e3779b97f4a7c15ULL+U(v[1])*0xd6e8feb86659fd93ULL+
            U(v[2])*0x632be59bd9b4e019ULL;
        h^=h>>30; h*=0xbf58476d1ce4e5b9ULL; h^=h>>27;
        h*=0x94d049bb133111ebULL; return h^(h>>31);
    }
};
const int L=46; const U ALL=(U(1)<<L)-1;
int s[L]; string H;
P affine(string r){P v=E; for(char c:r) v=step(v,c-'0',A); return v;}
const P od[2]={affine("121202120121201212012120212012120212012"),
               affine("212012120121201212021201212021201210212")};
string txt(U w){
    string r; for(int j=0;j<L;j++) if(w>>j&1) r+=H[j]; return r;
}
bool le(P v,U w){
    while(w){
        int j=63-__builtin_clzll(w); w^=U(1)<<j;
        if(v[s[j]]<0) v=step(v,s[j]);
    }
    return v==E;
}
struct Node{P v; U r;};
struct Small{
    vector<Node> a;
    vector<int> t;
    void reset(size_t n){
        size_t k=2; while(k*7<n*10) k*=2;
        t.assign(k,0); a.clear(); a.reserve(n);
    }
    void add(P v,U w){
        size_t m=t.size()-1,p=Hash{}(v)&m;
        while(int k=t[p]){if(a[k-1].v==v) return; p=(p+1)&m;}
        t[p]=a.size()+1; a.push_back({v,w});
    }
};
using Dict=unordered_map<P,U,Hash>;
bool add_interval(P x,Dict& D){
    P lo[L+1]; lo[L]=x;
    for(int j=L-1;j>=0;j--)
        lo[j]=lo[j+1][s[j]]<0?step(lo[j+1],s[j]):lo[j+1];
    if(lo[0]!=E) return false;
    Small a,b; a.reset(1); a.add(E,0);
    for(int j=0;j<L;j++){
        int i=s[j]; U bit=U(1)<<j;
        b.reset(2*a.a.size()); bool same=lo[j]==lo[j+1];
        for(auto &p:a.a){
            if(same||le(lo[j+1],p.r)) b.add(p.v,p.r);
            if(p.v[i]>0) b.add(step(p.v,i),p.r|bit);
        }
        swap(a,b);
    }
    for(auto &p:a.a) D.emplace(p.v,p.r);
    assert(D.count(x));
    return true;
}
int main(){
    int n,m; cin>>n>>m;
    vector<string> hs(n); vector<P> xs(m);
    for(auto &r:hs) cin>>r;
    for(auto &v:xs) cin>>v[0]>>v[1]>>v[2];
    unordered_set<P,Hash> seen;
    using K=array<int,3>;
    map<K,U> counts; array<U,3> ncuts{},neither{};
    U comparable=0,total_union=0;
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int parent=0;parent<n;parent++){
        H=hs[parent]; assert(H.size()==L);
        for(int j=0;j<L;j++) s[j]=H[j]-'0';
        Dict D; int ng=0;
        for(auto v:xs) ng+=add_interval(v,D);
        comparable+=ng; total_union+=D.size();
        vector<Node> a; for(auto &kv:D) a.push_back({kv.first,kv.second});
        sort(a.begin(),a.end(),[](auto &p,auto &q){
            int d=__builtin_popcountll(p.r)-__builtin_popcountll(q.r);
            return d?d>0:p.r<q.r;
        });
        int N=a.size(); vector<int> dep(N),off(N+1),edges;
        for(int y=0;y<N;y++){
            D.at(a[y].v)=y; dep[y]=L-__builtin_popcountll(a[y].r);
            assert(dep[y]>=0 && dep[y]<=10);
        }
        // Every length-36 vertex of this union is itself a lifted seed base.
        assert(count(dep.begin(),dep.end(),10)==ng);
        vector<char> original(N);
        for(int y=0;y<N;y++){
            auto [v,r]=a[y]; off[y]=edges.size();
            if(dep[y]==10) continue;
            auto av=affine(txt(r)); original[y]=(av==od[0]||av==od[1]);
            int64_t ks[L]; U mask=r; P p=E;
            while(mask){
                int j=__builtin_ctzll(mask); mask&=mask-1;
                ks[j]=p[s[j]]; assert(ks[j]>0); p=step(p,s[j]);
            }
            assert(p==v);
            P B[3]={C[0],C[1],C[2]}; mask=r;
            while(mask){
                int j=63-__builtin_clzll(mask),i=s[j]; mask^=U(1)<<j;
                auto b=B[i]; P u=v;
                for(int t=0;t<3;t++) u[t]+=ks[j]*b[t];
                if(y%997==0){
                    P direct=E; U dmask=r^(U(1)<<j);
                    while(dmask){
                        int jj=__builtin_ctzll(dmask); dmask&=dmask-1;
                        direct=step(direct,s[jj]);
                    }
                    assert(u==direct);
                }
                auto it=D.find(u);
                if(it!=D.end()){
                    int z=it->second;
                    assert(dep[z]>dep[y]&&(dep[z]-dep[y])%2);
                    edges.push_back(z);
                }
                for(int k=0;k<3;k++) for(int t=0;t<3;t++)
                    B[k][t]-=C[k][i]*b[t];
            }
        }
        off[N]=edges.size();
        vector<int> up(N); vector<char> above(N),mindet(N),odet(N);
        for(int w=0;w<N&&dep[w]<=2;w++){
            if(!seen.insert(a[w].v).second) continue;
            int wd=dep[w]; ncuts[wd]++;
            fill(up.begin(),up.end(),0); fill(above.begin(),above.end(),0);
            fill(mindet.begin(),mindet.end(),0); fill(odet.begin(),odet.end(),0);
            for(int y=w;y<N;y++){
                if(y!=w && !up[y]) continue;
                int q=up[y]+wd-dep[y]; assert(q>=0);
                assert(!mindet[y]||above[y]);
                int label=q?-1:!above[y]?0:mindet[y]?mindet[y]:-2;
                counts[{wd,0,label}]++;
                if(dep[y]==10){
                    counts[{wd,1,label}]++;
                    if(label>0 && !odet[y]){
                        if(neither[wd]++==0)
                            cout<<"neither original detects, depth "<<wd<<" w,x "<<txt(a[w].r)
                                <<" "<<txt(a[y].r)<<" first positive rise "<<label<<endl;
                    }
                }
                if(label==-2){
                    cout<<"HIT (6,3,6), J empty, w,x "<<txt(a[w].r)<<" "<<txt(a[y].r)
                        <<" base degree "<<L-wd<<endl;
                    bool found=false;
                    for(int z=w;z<y;z++) if(z==w||up[z]){
                        int degree=L-dep[z]+up[z];
                        if(find(edges.begin()+off[z],edges.begin()+off[z+1],y)
                            !=edges.begin()+off[z+1])
                            cout<<"neighbor "<<txt(a[z].r)<<" degree "<<degree<<endl;
                        if(!found&&degree>L-wd&&le(a[y].v,a[z].r)){
                            cout<<"positive z "<<txt(a[z].r)<<" degree "<<degree<<endl;
                            found=true;
                        }
                    }
                    assert(found); return 0;
                }
                for(int e=off[y];e<off[y+1];e++){
                    int z=edges[e],rise=dep[z]-dep[y]; up[z]++;
                    if(rise==1&&(q||above[y])) above[z]=1;
                    if(q){
                        if(!mindet[z]||rise<mindet[z]) mindet[z]=rise;
                        if(original[y]) odet[z]=1;
                    }
                }
            }
        }
        bool last=parent+1==n||sec()>252;
        if(parent==0 || (parent+1)%64==0 || last){
            cout<<"parents "<<parent+1<<"/"<<n<<" comparable parent/base pairs "<<comparable
                <<" parent/union incidences "<<total_union<<" unique cut tops "<<ncuts[0]<<","
                <<ncuts[1]<<","<<ncuts[2]<<" seconds "<<sec()<<endl;
            if(parent==0||last){
                for(auto [k,v]:counts)
                    cout<<"depth "<<k[0]<<(k[1]?" lift":" union")<<" category "<<k[2]
                        <<" count "<<v<<endl;
                cout<<"neither original detects but positivity above a zero seed lift, by depth "
                    <<neither[0]<<","<<neither[1]<<","<<neither[2]<<endl;
            }
        }
        if(last) break;
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    p=Path(tmp); (p/'scan.cpp').write_text(src)
    subprocess.run(['g++','-std=c++17','-O3','-fsanitize=signed-integer-overflow',
                    '-fno-sanitize-recover=signed-integer-overflow',str(p/'scan.cpp'),
                    '-o',str(p/'scan')],check=True)
    subprocess.run([str(p/'scan')],input=inp,text=True,check=True)
```
