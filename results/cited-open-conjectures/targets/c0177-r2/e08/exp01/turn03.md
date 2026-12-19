```python
from pathlib import Path
from itertools import combinations, product
import networkx as nx
import subprocess, time

w = Path("/tmp/p4caps_i9vc18w3")
V = ["".join(z) for z in combinations("12345", 2)]
P = nx.Graph()
P.add_nodes_from(V)
P.add_edges_from((u,v) for u,v in combinations(V,2) if set(u).isdisjoint(v))
K = P.subgraph(sorted(set(V)-{"12","34"})).copy()
order = sorted(K)
ports = ["35","45","15","25"]
D = dict(nx.all_pairs_shortest_path_length(K))
R = [1,1,2,3]
rows = []
for x in product(range(4),repeat=8):
    if next((c for c in x if c < 2), 1) != 0:
        continue
    if all(x[i]!=x[j] or D[order[i]][order[j]]>R[x[i]] for i,j in combinations(range(8),2)):
        rows.append([min([R[c]]+[D[p][v] for i,v in enumerate(order) if x[i]==c])
                     for p in ports for c in range(4)])
assert len(rows)==54
(w/"core.tbl").write_text("".join(" ".join(map(str,row))+"\n" for row in rows))

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint32_t; using H=uint64_t;
struct T { H x[3]{}; };
constexpr H ALL=(H(1)<<54)-1;
int pc(U x){return __builtin_popcount(x);}
int hc(H x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctz(x);}
const int perm[3][4]={{0,1,2,3},{0,2,1,3},{0,3,1,2}};
const int R[4]={1,1,2,3};
T lookup[256][4], initial[64];
int profile[54][4][4];
void prepare(){
    ifstream in("core.tbl");
    for(auto& row:profile)for(auto& p:row)for(int& x:p)in>>x;
    assert(in);
    for(int h=0;h<54;h++)for(int m=0;m<3;m++){
        H bit=H(1)<<h;
        for(int s=0;s<256;s++)for(int c=0;c<4;c++){
            bool ok=true;
            for(int j=0;j<4;j++) if(((s>>(2*perm[m][j]))&3)+1+profile[h][j][c]<=R[c])ok=false;
            if(ok)lookup[s][c].x[m]|=bit;
        }
        for(int s=0;s<64;s++){
            bool ok=true;int k=0;
            for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,k++)
                if(s>>k&1){
                    int a=0,b=0;while(perm[m][a]!=i)++a;while(perm[m][b]!=j)++b;
                    if(!profile[h][a][3]&&!profile[h][b][3])ok=false;
                }
            if(ok)initial[s].x[m]|=bit;
        }
    }
}
U adj[16], ball[16][4], pmask;
T const* accessrow[16];
T found,want;
int n,cutoff;
long long visits=0;
void dfs(U rem,U d0,U d1,U d2,U d3,T t){
    for(int m=0;m<3;m++)t.x[m]&=want.x[m];
    if(!(t.x[0]|t.x[1]|t.x[2]))return;
    if(!rem){
        for(int m=0;m<3;m++)if(t.x[m]){
            found.x[m]|=t.x[m];
            want.x[m]=hc(found.x[m])>cutoff?0:(ALL&~found.x[m]);
        }
        return;
    }
    ++visits;
    U a=d0|d1,b=d2|d3;
    if(rem&~(a|b))return;
    U e=d0&d1,f=d2&d3;
    U cand=rem&~(e|f|(a&b));
    if(!cand)cand=rem&~((e&b)|(f&a));
    if(!cand)cand=rem&~(e&f);
    if(!cand)cand=rem;
    if(cand&pmask)cand&=pmask;
    int v=lo(cand);U bit=1u<<v;rem^=bit;
    const T* ar=accessrow[v];
    for(int c=0;c<4;c++){
        if(!((c==0?d0:c==1?d1:c==2?d2:d3)&bit))continue;
        T u;
        for(int m=0;m<3;m++)u.x[m]=t.x[m]&ar[c].x[m];
        U keep=~ball[v][c];
        dfs(rem,c==0?d0&keep:d0,c==1?d1&keep:d1,c==2?d2&keep:d2,c==3?d3&keep:d3,u);
        if(!(want.x[0]|want.x[1]|want.x[2]))return;
    }
}
U nb(U x){U r=0;while(x){r|=adj[lo(x)];x&=x-1;}return r;}
int main(int argc,char** argv){
    prepare();
    n=atoi(argv[1]); bool full=atoi(argv[2]); 
    int start=argc>3?atoi(argv[3]):0, end=argc>4?atoi(argv[4]):999999;
    int best=argc>5?atoi(argv[5]):55;
    int ix=-1,wi=-1,wm=-1,wp[4]={};H witness=0;
    long long cuts=0,skip=0,ties=0,bases=0,hist[55]={};
    U all=(1u<<n)-1;
    auto tm=chrono::steady_clock::now();
    ifstream in("base"+to_string(n)+".txt");assert(in);
    while(in>>adj[0]){
        for(int i=1;i<n;i++)in>>adj[i];
        ++ix;if(ix<start)continue;if(ix>=end)break;++bases;
        vector<pair<int,int>> E;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(adj[i]>>j&1)E.emplace_back(i,j);
        for(int ei=0;ei<(int)E.size();ei++)for(int fi=ei+1;fi<(int)E.size();fi++){
            auto [i,j]=E[ei];auto [k,l]=E[fi];
            if(i==k||i==l||j==k||j==l)continue;
            auto flip=[&](){adj[i]^=1u<<j;adj[j]^=1u<<i;adj[k]^=1u<<l;adj[l]^=1u<<k;};
            flip();
            U seen=1;
            for(;;){U y=seen|nb(seen);if(y==seen)break;seen=y;}
            if(seen!=all){++skip;flip();continue;}
            ++cuts;
            int p[4]={i,j,k,l};
            pmask=(1u<<i)|(1u<<j)|(1u<<k)|(1u<<l);
            for(int v=0;v<n;v++){
                U x=adj[v]|(1u<<v);ball[v][0]=ball[v][1]=x;
                x|=nb(x);ball[v][2]=x;ball[v][3]=x|nb(x);
                int s=0;
                for(int h=0;h<4;h++){
                    int z=v==p[h]?0:(adj[v]>>p[h]&1)?1:(x>>p[h]&1)?2:3;
                    s|=z<<(2*h);
                }
                accessrow[v]=lookup[s];
            }
            int s=0,h=0;
            for(int a=0;a<4;a++)for(int b=a+1;b<4;b++,h++)s|=((adj[p[a]]>>p[b])&1)<<h;
            found=T{};want=T{{ALL,ALL,ALL}};cutoff=full?54:best;
            dfs(all,all,all,all,all,initial[s]);
            for(int m=0;m<3;m++){
                int value=hc(found.x[m]);
                if(full)hist[value]++;
                if(value<best){best=value;ties=0;wi=-1;}
                if(value==best){
                    ++ties;
                    if(wi<0){wi=ix;wm=m;copy(p,p+4,wp);witness=found.x[m];}
                }
            }
            flip();
        }
    }
    cout<<"n "<<n<<" base_range ["<<start<<","<<start+bases<<") connected_cuts "<<cuts
        <<" disconnected_cuts "<<skip<<" matchings "<<3*cuts<<" min_labelled "<<2*best
        <<" ties "<<ties<<" example_base "<<wi<<" cut_ports";
    for(int z:wp)cout<<" "<<z;
    cout<<" matching "<<wm<<" normalized_survivor_mask "<<hex<<witness<<dec
        <<" dfs_nodes "<<visits<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tm).count()<<endl;
    if(full){cout<<"labelled survivor histogram:";for(int z=0;z<=54;z++)if(hist[z])cout<<" "<<2*z<<":"<<hist[z];cout<<endl;}
}
'''
(w/"caps.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-march=native","caps.cpp","-o","caps"],cwd=w,check=True)
for n in (4,6,8,10,12):
    subprocess.run(["./caps",str(n),str(int(n<=10))],cwd=w,check=True,timeout=140)
```
