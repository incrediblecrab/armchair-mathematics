```python
from itertools import product, combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

def closed(n):
    ans = []
    for d in range(1, n//2+1):
        for gaps in product((1,2), repeat=d-1):
            cuts = [0]
            for g in gaps:
                cuts.append(cuts[-1]+g)
            start = list(range(cuts[-1]+2))
            for w in product(cuts, repeat=n):
                if any(w.count(c)<2 for c in cuts):
                    continue
                p = start.copy()
                for c in w:
                    p[c],p[c+1] = p[c+1],p[c]
                if p == start:
                    ans.append(w)
    return ans

def canon(w, equal):
    ws = [w,w[::-1]]
    if equal:
        ws += [tuple(c^8 for c in v) for v in ws[:]]
    return min(v[t:]+v[:t] for v in ws for t in range(8))

def shape(w):
    p = [list(range(8)),list(range(8))]
    path = []
    for c in w:
        path.append(tuple(map(tuple,p)))
        i,j = divmod(c,8)
        p[i][j],p[i][j+1] = p[i][j+1],p[i][j]
    if len(set(path)) != 8:
        return None
    for t in range(8):
        i = w[t]//8
        for h in range(1,8):
            if w[(t+h-1)%8]//8 != i:
                break
            if h>=3:
                a,b = path[t][i],path[(t+h)%8][i]
                ds = [j for j in range(8) if a[j]!=b[j]]
                if len(ds)==2 and ds[1]==ds[0]+1:
                    return 1
    return 0

cat = {n:closed(n) for n in (2,4,6)}
lines = []
for n in (2,4):
    words = set()
    for pos in combinations(range(8),n):
        ix = set(pos)
        for a,b in product(cat[n],cat[8-n]):
            ia,ib = iter(a),iter(b)
            words.add(canon(tuple(next(ia) if t in ix else 8+next(ib)
                                  for t in range(8)),n==4))
    for w in sorted(words):
        sc = shape(w)
        if sc is not None:
            lines.append(" ".join(map(str,(n,sc,*w))))
assert len(lines)==151

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using P=array<int,8>;
using U=uint64_t;
struct Run { P p{}, pos{}, block{}; };
struct Edge { int i,x,y,z,R,cell; };
struct Key {
    int r,c,turn; U a,b;
    bool operator==(const Key& k) const {
        return r==k.r && c==k.c && turn==k.turn && a==k.a && b==k.b;
    }
};
U pmask[256];
int pc(int x){return __builtin_popcount((unsigned)x);}
U pb(int x,int y){if(x>y)swap(x,y);return U(1)<<(8*x+y);}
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
using Mat=array<array<long long,6>,6>;
long long det(Mat a,int n){
    long long prev=1,sign=1;
    for(int k=0;k<n-1;k++){
        if(!a[k][k]){
            int j=k+1;while(j<n&&!a[j][k])++j;
            if(j==n)return 0;
            swap(a[j],a[k]);sign=-sign;
        }
        long long piv=a[k][k];
        for(int i=k+1;i<n;i++)for(int j=k+1;j<n;j++)
            a[i][j]=(a[i][j]*piv-a[i][k]*a[k][j])/prev;
        prev=piv;
    }
    return n?sign*a[n-1][n-1]:1;
}
using Row=array<int,24>;
bool feasible(const Row* rows,int n){
    Mat g{};
    for(int i=0;i<n;++i)for(int j=0;j<=i;++j){
        g[i][j]=g[j][i]=inner_product(rows[i].begin(),rows[i].end(),rows[j].begin(),0);
        if(i==j&&!g[i][i])return false;
    }
    if(det(g,n))return true;
    for(int s=1;s<(1<<n);++s){
        int k=pc(s);if(k<2)continue;
        int idx[6],h=0;for(int j=0;j<n;++j)if(s>>j&1)idx[h++]=j;
        Mat a{};
        for(int i=0;i<k;++i)for(int j=0;j<k;++j)a[i][j]=g[idx[i]][idx[j]];
        if(det(a,k-1)==0 || det(a,k)!=0)continue;
        bool positive=true;
        for(int j=0;j<k-1 && positive;++j){
            Mat b=a;
            for(int i=0;i<k-1;++i)b[i][j]=a[i][k-1];
            positive=det(b,k-1)<0;
        }
        if(positive)return false;
    }
    return true;
}
long long counts[2][2][6]{}, byshape[151]{};
void test(int tid,int n,int sc,int m,const P& w,const P& na,const P& nb,
          const Run& l,const Run& r){
    auto &ct=counts[n==4][sc]; ++ct[0];
    const Run* L[]={&l,&r};
    P p[9][2]{};p[0][0]=l.p;p[0][1]=r.p;
    P below[2]{},cuts{};
    for(int i=0;i<2;++i){
        int seen=0;
        for(int j=m-1;j>=0;--j){int x=p[0][i][j];below[i][x]=seen;seen|=1<<x;}
    }
    int par[64]; fill(par,par+64,-1);
    U hist[9][2]{};
    Edge es[8];
    for(int t=0;t<8;++t){
        int i=w[t]/8,j=w[t]%8,o=1-i,c=L[i]->pos[(i?nb:na)[j]];
        cuts[t]=8*i+c;
        int x=p[t][i][c],y=p[t][i][c+1],z=(below[o][x]&(1<<y))?x:y;
        int R=(1<<x)|(1<<y)|(below[i][z]&below[o][z]);
        int cell=8*l.block[z]+r.block[z], parity=(12-pc(R)-i)&1;
        if(par[cell]!=-1 && par[cell]!=parity)return;
        par[cell]=parity;
        es[t]={i,x,y,z,R,cell};
        hist[t+1][0]=hist[t][0];hist[t+1][1]=hist[t][1];
        hist[t+1][i]^=pb(x,y);
        p[t+1][0]=p[t][0];p[t+1][1]=p[t][1];
        swap(p[t+1][i][c],p[t+1][i][c+1]);
        below[i][x]^=1<<y;below[i][y]^=1<<x;
    }
    assert(hist[8][0]==0&&hist[8][1]==0);++ct[1];
    bool anchor=false;
    for(auto e:es){
        bool shared=false;
        for(auto f:es)if((e.i!=f.i || pb(e.x,e.y)!=pb(f.x,f.y)) &&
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
        anchor|=possible;
    }
    if(!anchor)return;
    ++ct[2];
    // Run twice: first leave each entire residual payoff unknown; then
    // peel every forced known pick before assigning unknown tail payoffs.
    for(int peel=0;peel<2;++peel){
        Row rows[2][6]{};int nr[2]{},nk[2]{};
        Key keys[2][16];
        for(int t=0;t<8;++t){
            auto e=es[t];int i=e.i;
            auto& row=rows[i][nr[i]++];
            for(int d=0;d<2;++d){
                int rem=e.R,turn=i,sgn=d?1:-1,h=t+d;
                while(peel && rem){
                    int j=0;while(!(rem>>p[h][turn][j]&1))++j;
                    int x=p[h][turn][j];
                    // Every residual spectator lies below the entire block
                    // containing z in BOTH reports. No spectator was peeled.
                    if(L[turn]->block[x]!=L[turn]->block[e.z] &&
                       L[turn]->pos[x]>L[turn]->pos[e.z])break;
                    if(turn==i)row[x]+=sgn;
                    rem^=1<<x;turn^=1;
                }
                U mask=pmask[rem];
                Key k{rem,e.cell,turn,hist[h][0]&mask,hist[h][1]&mask};
                int q=0;while(q<nk[i] && !(keys[i][q]==k))++q;
                if(q==nk[i])keys[i][nk[i]++]=k;
                row[8+q]+=sgn;
            }
        }
        if(!feasible(rows[0],nr[0])||!feasible(rows[1],nr[1]))return;
        ++ct[3+peel];
    }
    ++byshape[tid];
    if(!sc && byshape[tid]==1 && ct[5]<3){
        ++ct[5];
        cout<<"survivor example: shape "<<tid<<" split "<<n<<"+"<<(8-n)<<" marked ";
        for(int j=0;j<m;++j)cout<<l.p[j];
        cout<<'/';for(int j=0;j<m;++j)cout<<r.p[j];
        cout<<" encoded cuts ";for(int c:cuts)cout<<"0123456789abcdef"[c];
        cout<<'\n';
    }
}
int main(){
    for(int R=0;R<256;++R)
        for(int x=0;x<8;++x)for(int y=x+1;y<8;++y)
            if((R>>x&1)&&(R>>y&1))pmask[R]|=pb(x,y);
    int n,sc,tid=0,shapes[2][2]{};
    while(cin>>n>>sc){
        P w{},id{},bn{};iota(id.begin(),id.end(),0);
        int cm[2]{},s[2]{};
        for(int& v:w){cin>>v;cm[v/8]|=1<<(v%8);s[v/8]=max(s[v/8],v%8+2);}
        int a=s[0],b=s[1];
        bool internal=(cm[0]&(cm[0]>>1)) || (cm[1]&(cm[1]>>1));
        auto glue=[&](auto&& self,int j,int used,int fresh)->void{
            if(j==b){
                if(!internal&&!used)return;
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
        shapes[n==4][sc]+=byshape[tid]!=0;
        ++tid;
    }
    for(int split=0;split<2;++split)for(int sh=0;sh<2;++sh){
        cout<<(split?"4+4":"2+6")<<" shortcut="<<sh<<" counts:";
        for(int j=0;j<5;++j)cout<<' '<<counts[split][sh][j];
        cout<<" surviving-shapes="<<shapes[split][sh]<<'\n';
    }
}
'''
with TemporaryDirectory(prefix="irr8-") as tmp:
    wd=Path(tmp)
    (wd/"filter.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","filter.cpp","-o","filter"],cwd=wd,check=True)
    print("Columns: overlapping layouts; consistent cell parity; possible shared minimum;"
          " feasible residual payoff inequalities; feasible after forced RR picks",flush=True)
    subprocess.run([str(wd/"filter")],cwd=wd,input="\n".join(lines)+"\n",
                   text=True,check=True,timeout=240)
```
