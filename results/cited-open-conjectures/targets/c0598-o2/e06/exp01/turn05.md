```python
import itertools, subprocess, tempfile
from pathlib import Path
import networkx as nx

codes = """0000000001001000000110011000010000110101010000110100000100000110111001010010101010100011000
0000000000000000000110001010000110000110010011010100101110100100111110001110001111110000000
0000000001001000100110101010011010000111000001000110111100101101101010101101001011001110000
0000010100100000001110010110010101000110010001001100111101010101101101001101001110001110000
0000000000000010001010010011010110010110101000111010000100110010111010101010101011010011000
0000000001001000100110101010100011011001011000110100011101100110011110100101001111001010000
0000000101011001001011010100000101010010101000100001111100011001101111000000111111000011000
0011000000000000000010000100010100110101110001010001101101011001000011111100001100111100000
0000000000000010011010101010101001011100011000111100011101110010101101101010001110101100000
0011000000000000000010000101010101011010010100101101001101010101000011110100001100111000001
0000111010110000010010100100100100000010010110100101011100100110110001111110001110001110000
0000000011001100100010100100010100110110001101001010101100110100101010010110011010101010100
0000010100100000001110001110011001010110011001010100101101010101001101000101011101001010100
0000010100100000001110010110010101100110010101001101001101010011001101000110101110001001010""".split()
assert len(set(codes)) == 14 and all(len(s)==91 for s in codes)
graphs = []
for s in codes:
    g = nx.empty_graph(14)
    g.add_edges_from((i,j) for c,(j,i) in zip(s,((j,i) for j in range(14) for i in range(j))) if c=="1")
    graphs.append(g)
    assert nx.is_connected(g)
    assert all(not(set(g[i]) <= set(g[j])|{j}) for i,j in itertools.permutations(g,2))
    hits = 0
    for six in itertools.combinations(g,6):
        deg = [sum(g.has_edge(i,j) for j in six) for i in six]
        if sorted(deg)==[1,1,2,2,2,2] and nx.is_connected(g.subgraph(six)):
            hits += 1
    assert hits == 0

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using U=unsigned;
int pc(U x){return __builtin_popcount(x);}
int id(U x){return __builtin_ctz(x);}
U B(int i){return 1u<<i;}
#define EACH(i,z) for(U T##i=(z),i;T##i&&((i=id(T##i)),true);T##i&=T##i-1)
constexpr U full=16383;
struct G{
    int n=14;array<U,21>a{};
    void add(U x){a[n]=x;EACH(i,x)a[i]|=B(n);n++;}
    bool path(int i,U s,int k)const{
        U t=s&a[i];if(k==1)return t;
        EACH(j,t)if(path(j,s&~a[i],k-1))return true;
        return false;
    }
    bool p6()const{
        for(int i=n-1;i>=0;i--)if(path(i,(B(n)-1)^B(i),5))return true;
        return false;
    }
};
struct Game{
    U dil[2][128]={};
    Game(const G&g){
        for(int h=0;h<2;h++)for(U s=1;s<128;s++){
            int i=id(s)+7*h;
            dil[h][s]=dil[h][s&(s-1)]|((g.a[i]|B(i))&full);
        }
    }
    // Return 0 for a winning opening, else number of evasion states with unordered cops.
    int states(const G&g)const{
        U s[21][21],t[21][21],q[21][21];
        for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++)
            if(!(s[i][j]=full&~(B(i)|B(j)|g.a[i]|g.a[j])))return 0;
        for(;;){
            for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++){
                U x=s[i][j];t[i][j]=dil[0][x&127]|dil[1][x>>7];
            }
            for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++){
                U x=t[i][j];EACH(k,g.a[i])x&=t[k][j];q[i][j]=x;
            }
            bool ch=false;
            for(int i=0;i<g.n;i++)for(int j=0;j<g.n;j++){
                U x=s[i][j]&q[i][j];EACH(k,g.a[j])x&=q[i][k];
                if(!x)return 0;ch|=x!=s[i][j];s[i][j]=x;
            }
            if(!ch){
                int count=0;
                for(int i=0;i<g.n;i++)for(int j=i;j<g.n;j++)count+=pc(s[i][j]);
                return count;
            }
        }
    }
};
int main(){
    for(int h=0;;h++){
        G H;if(!(cin>>H.a[0]))break;
        for(int i=1;i<14;i++)cin>>H.a[i];Game gm(H);
        int cert=gm.states(H);assert(cert>0);
        G base=H;base.add(0);
        U cap=0;
        for(int i=0;i<14;i++)if(pc(H.a[i])<6)cap|=B(i);
        vector<U> ms;
        int all=0,p=0;
        for(U x=cap;x;x=(x-1)&cap)if(pc(x)<=5){
            ++all;G g=base;g.add(B(14)|x);
            if(g.p6())continue;++p;
            if(gm.states(g))ms.push_back(x);
        }
        long long pair0=0,pair1=0,both=0;
        vector<bool> seen(ms.size());
        for(int i=0;i<(int)ms.size();i++)for(int j=i;j<(int)ms.size();j++){
            U x=ms[i],y=ms[j];
            bool ok=true;EACH(k,x&y)if(pc(H.a[k])+2>6)ok=false;
            if(!ok)continue;
            int ways=0;
            for(int e=0;e<=1;e++){
                if(e&&(pc(x)==5||pc(y)==5))continue;
                G g=base;g.add(B(14)|x);g.add(B(14)|y|(e?B(15):0));
                if(g.p6()||!gm.states(g))continue;
                ++ways;(e?pair1:pair0)++;seen[i]=seen[j]=true;
            }
            both+=(ways==2);
        }
        cout<<"H="<<h<<" core_evasion="<<cert<<" eligible="<<all<<" P6free="<<p
            <<" guard_surviving_singles="<<ms.size()<<" pair_nonedge="<<pair0
            <<" pair_edge="<<pair1<<" ambiguous="<<both
            <<" extendible_mask_count="<<count(seen.begin(),seen.end(),true)<<endl;
    }
}
'''
with tempfile.TemporaryDirectory(prefix="outer14-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","s.cpp","-o","go"],cwd=w,check=True)
    data = "".join(" ".join(str(sum(1<<j for j in g[i])) for i in range(14))+"\n" for g in graphs)
    subprocess.run([str(w/"go")],input=data,text=True,cwd=w,check=True,timeout=265)
```
