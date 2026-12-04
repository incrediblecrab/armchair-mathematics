```python
import gzip, json, os, shutil, subprocess, tempfile
from pathlib import Path

src = Path("/tmp/irr8-catalog-xhj4gzk3.json.gz")
with gzip.open(src, "rt") as f:
    templates = json.load(f)["templates"]
wd = Path(tempfile.mkdtemp(prefix="irr8-layouts-"))
(wd/"templates").write_text("".join(
    f"{n} {int(sc)} " + " ".join(map(str,w)) + "\n" for n,w,sc in templates))
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,8>;
using U=uint64_t;
struct Run { P p{}, pos{}, block{}; };
struct Edge { int i,x,y,z,R,cell,unit; };
struct Key {
    int r,c,i;
    U a,b;
    bool operator==(const Key& k) const {
        return r==k.r && c==k.c && i==k.i && a==k.a && b==k.b;
    }
};
U pmask[256];
int pc(int x){return __builtin_popcount((unsigned)x);}
U pairbit(int x,int y){if(x>y)swap(x,y);return U(1)<<(8*x+y);}
bool acyclic(unsigned g[],int n){
    for(int k=0;k<n;++k) for(int j=0;j<n;++j)
        if((g[j]>>k)&1)g[j]|=g[k];
    for(int j=0;j<n;++j)if((g[j]>>j)&1)return false;
    return true;
}
vector<Run> layouts(int m,int a,const P& names,int cm){
    vector<vector<int>> blocks;
    for(int j=0;j<a;++j){
        if(!j || !(cm & (1<<(j-1)))) blocks.push_back({});
        blocks.back().push_back(names[j]);
    }
    int nb=blocks.size(), present=0;
    for(int j=0;j<a;++j)present|=1<<names[j];
    for(int j=0;j<m;++j)if(!(present&(1<<j)))blocks.push_back({j});
    vector<int> t(blocks.size());
    iota(t.begin(),t.end(),0);
    vector<Run> res;
    do{
        int wanted=0,h=0;Run cur;
        for(int u:t){
            if(u<nb && u!=wanted++)break;
            for(int x:blocks[u]){
                cur.p[h]=x;cur.pos[x]=h++;cur.block[x]=u;
            }
        }
        if(h==m)res.push_back(cur);
    }while(next_permutation(t.begin(),t.end()));
    return res;
}
long long counts[2][2][6]{}, pertemplate[160]{};
ofstream save("surviving-layouts");
void test(int tid,int n,int sc,int m,const P& w,const P& names0,const P& names1,
          const Run& l,const Run& r){
    auto &ct=counts[n==4][sc]; ++ct[0];
    const Run* L[]={&l,&r};
    P p[2]={l.p,r.p}, below[2]{}, cuts{};
    for(int i=0;i<2;++i){
        int seen=0;
        for(int j=m-1;j>=0;--j){below[i][p[i][j]]=seen;seen|=1<<p[i][j];}
    }
    int par[64]; fill(par,par+64,-1);
    U hist[9][2]{};
    Edge es[8];
    for(int t=0;t<8;++t){
        int i=w[t]/8, j=w[t]%8;
        int c=L[i]->pos[(i?names1:names0)[j]];
        cuts[t]=8*i+c;
        int x=p[i][c],y=p[i][c+1],o=1-i;
        int z=(below[o][x]&(1<<y))?x:y, other=x^y^z;
        int R=(1<<z)|(1<<other)|(below[i][z]&below[o][z]);
        // A spectator is below z in both reports exactly according to its
        // gaps relative to z's two immutable blocks, even when z moves.
        int cell=8*l.block[z]+r.block[z], parity=(12-pc(R)-i)&1;
        if(par[cell]!=-1 && par[cell]!=parity)return;
        par[cell]=parity;
        // If the opponent's first two residual items are the endpoints in
        // either ordering of the mover, the only ownership change is x->y.
        int unit=L[o]->block[z]==L[o]->block[other] &&
                 !(R & below[o][z] & ~below[o][other] & ~(1<<other));
        es[t]={i,x,y,z,R,cell,unit};
        hist[t+1][0]=hist[t][0];hist[t+1][1]=hist[t][1];
        hist[t+1][i]^=pairbit(x,y);
        swap(p[i][c],p[i][c+1]);
        below[i][x]^=1<<y;below[i][y]^=1<<x;
    }
    assert(hist[8][0]==0 && hist[8][1]==0); ++ct[1];
    // An isolated minimum can be excluded without assuming where spectators
    // sit if a strictly smaller residual is forced by block positions.
    bool possibleAnchor=false;
    for(int t=0;t<8;++t){
        auto e=es[t];bool shared=false;
        for(auto f:es)if((e.i!=f.i || pairbit(e.x,e.y)!=pairbit(f.x,f.y)) &&
                ((1<<e.x|1<<e.y)&(1<<f.x|1<<f.y)))shared=true;
        if(!shared)continue;
        bool possible=true;
        for(auto f:es){
            bool subset=true;
            for(int i=0;i<2;++i)
                if(L[i]->block[f.z]!=L[i]->block[e.z] &&
                   L[i]->pos[f.z]<L[i]->pos[e.z])subset=false;
            if(subset && pc(f.R)<pc(e.R))possible=false;
        }
        possibleAnchor|=possible;
    }
    if(!possibleAnchor)return;
    ++ct[2];
    Key keys[16];int nk=0;
    auto id=[&](Key k){
        for(int j=0;j<nk;++j)if(keys[j]==k)return j;
        keys[nk]=k;return nk++;
    };
    unsigned inequalities[16]{},units[2][8]{};
    for(int t=0;t<8;++t){
        auto e=es[t];U mask=pmask[e.R];
        auto key=[&](int h){return Key{e.R,e.cell,e.i,hist[h][0]&mask,hist[h][1]&mask};};
        int a=id(key(t)),b=id(key(t+1));
        inequalities[a]|=1u<<b;
        if(inequalities[b]&(1u<<a))return;
        if(e.unit)units[e.i][e.x]|=1u<<e.y;
    }
    ++ct[3];
    if(!acyclic(inequalities,nk))return;
    ++ct[4];
    if(!acyclic(units[0],m)||!acyclic(units[1],m))return;
    ++ct[5]; ++pertemplate[tid];
    save<<tid<<' '<<n<<' '<<sc<<' ';
    for(int j=0;j<m;++j)save<<l.p[j];
    save<<' ';for(int j=0;j<m;++j)save<<r.p[j];
    save<<' ';for(int c:cuts)save<<"0123456789abcdef"[c];
    save<<'\n';
}
int main(){
    for(int R=0;R<256;++R)
        for(int x=0;x<8;++x)for(int y=x+1;y<8;++y)
            if((R>>x&1)&&(R>>y&1))pmask[R]|=pairbit(x,y);
    ifstream in("templates");int n,sc,tid=0;
    while(in>>n>>sc){
        P w{},id{},bn{};iota(id.begin(),id.end(),0);
        int cm[2]{},s[2]{};
        for(int& v:w){in>>v; cm[v/8]|=1<<(v%8);s[v/8]=max(s[v/8],v%8+2);}
        int a=s[0],b=s[1];
        // Connected cut positions give immutable contiguous blocks in each
        // report. Only cross-report identifications of marked items remain.
        bool internal=(cm[0]&(cm[0]>>1)) || (cm[1]&(cm[1]>>1));
        auto glue=[&](auto&& self,int j,int used,int fresh)->void{
            if(j==b){
                if(!internal && !used)return;
                int m=fresh;assert(m<=7);
                auto ls=layouts(m,a,id,cm[0]),rs=layouts(m,b,bn,cm[1]);
                for(const auto& l:ls)for(const auto& r:rs)test(tid,n,sc,m,w,id,bn,l,r);
                return;
            }
            for(int x=0;x<a;++x)if(!(used>>x&1)){
                bn[j]=x;self(self,j+1,used|(1<<x),fresh);
            }
            bn[j]=fresh;self(self,j+1,used,fresh+1);
        };
        glue(glue,0,0,a);
        ++tid;
    }
    for(int split=0;split<2;++split)for(int sh=0;sh<2;++sh){
        cout<<(split?"4+4":"2+6")<<" shortcut="<<sh<<" counts:";
        for(auto c:counts[split][sh])cout<<' '<<c;
        int j=0,nt=0;ifstream f("templates");while(f>>n>>sc){
            int tmp;for(int z=0;z<8;++z)f>>tmp;
            nt+=((n==4)==split && sc==sh && pertemplate[j]>0);++j;
        }
        cout<<" surviving-shapes="<<nt<<'\n';
    }
}
'''
(wd/"filter.cpp").write_text(cpp)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "No C++ compiler found"
subprocess.run([cc,"-std=c++17","-O3","filter.cpp","-o","filter"],cwd=wd,check=True)
print("Columns: all overlapping layouts, cell parity, possible shared minimum,"
      " no opposite residual inequalities, residual DAG, pure-exchange DAG")
subprocess.run([str(wd/"filter")],cwd=wd,check=True,timeout=240)
print("Workspace:",wd)
```
