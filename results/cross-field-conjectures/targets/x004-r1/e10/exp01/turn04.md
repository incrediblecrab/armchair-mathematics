```python
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# Repeat independently, now INCLUDING layouts with eight distinct endpoints,
# and WITHOUT requiring a shared minimum or dropping any best-response shortcut.
def projections(n):
    ans = []
    for d in range(1, n//2 + 1):
        for gaps in product((1, 2), repeat=d-1):
            cuts = [0]
            for g in gaps:
                cuts.append(cuts[-1] + g)
            p = list(range(cuts[-1] + 2))
            def walk(w, inv, seen):
                if len(w) == n:
                    if not inv and len(seen) == d:
                        ans.append(w)
                    return
                for c in cuts:
                    new = inv + (1 if p[c] < p[c+1] else -1)
                    if new > n-len(w)-1:
                        continue
                    p[c], p[c+1] = p[c+1], p[c]
                    walk(w+(c,), new, seen|{c})
                    p[c], p[c+1] = p[c+1], p[c]
            walk((), 0, set())
    return ans

def canon(w, equal):
    words = (w, w[::-1])
    if equal:
        words += tuple(tuple(x ^ 8 for x in v) for v in words)
    return min(v[t:]+v[:t] for v in words for t in range(8))

def simple(w):
    p = [list(range(8)), list(range(8))]
    seen = set()
    for x in w:
        key = tuple(map(tuple,p))
        if key in seen:
            return False
        seen.add(key)
        i,c = divmod(x,8)
        p[i][c],p[i][c+1] = p[i][c+1],p[i][c]
    assert tuple(map(tuple,p)) == (tuple(range(8)),)*2
    return True

P = {n:projections(n) for n in (2,4,6)}
lines = []
for n in (2,4):
    words = set()
    for a,b in product(P[n],P[8-n]):
        for left in combinations(range(8),n):
            v,u = iter(a),iter(b)
            w = tuple(next(v) if h in left else next(u)+8 for h in range(8))
            words.add(canon(w,n==4))
    simple_words = sorted(w for w in words if simple(w))
    print("split",n,8-n,"shapes",len(words),"simple",len(simple_words),flush=True)
    lines += [" ".join(map(str,(n,*w))) for w in simple_words]

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using P=array<int,8>;
using B=array<unsigned char,8>;
int w[8], cm[2], sz[2], n, m, tid;
P names[2];
int parity[256];
struct Path {
    B block{}, originalPos{}, x{}, y{};
    B p[9]{}, pos[9]{}, suffix[9]{};
};
vector<Path> paths(int i){
    vector<vector<int>> blocks;
    int active=0;
    for(int k=0;k<sz[i];++k){
        if(!k || !(cm[i]>>(k-1)&1))blocks.emplace_back();
        blocks.back().push_back(names[i][k]);
        active |= 1<<names[i][k];
    }
    int nb=blocks.size();
    vector<Path> out;
    Path u;
    auto build=[&](auto&& self,int done,int free,int next,int h)->void{
        if(h==m){
            for(int t=0;t<=8;++t){
                int suffix=0;
                for(int j=m-1;j>=0;--j){
                    int x=u.p[t][j];u.pos[t][x]=j;
                    u.suffix[t][x]=(suffix|=1<<x);
                }
                if(t==8)break;
                u.p[t+1]=u.p[t];
                if(w[t]/8!=i)continue;
                int c=u.originalPos[names[i][w[t]%8]];
                u.x[t]=u.p[t][c];u.y[t]=u.p[t][c+1];
                swap(u.p[t+1][c],u.p[t+1][c+1]);
            }
            assert(u.p[0]==u.p[8]);
            out.push_back(u);return;
        }
        if(done<nb){
            int k=h;
            for(int x:blocks[done]){
                u.originalPos[x]=k;u.block[x]=next;u.p[0][k++]=x;
            }
            self(self,done+1,free,next+1,k);
        }
        for(int s=free;s;s&=s-1){
            int x=__builtin_ctz((unsigned)s);
            u.originalPos[x]=h;u.block[x]=next;u.p[0][h]=x;
            self(self,done,free^(1<<x),next+1,h+1);
        }
    };
    build(build,0,((1<<m)-1)^active,0,0);
    return out;
}
struct Key {
    uint32_t a,b;int cell,agent;
    bool operator==(const Key& k) const {
        return a==k.a && b==k.b && cell==k.cell && agent==k.agent;
    }
};
uint32_t pack(const B& p,int mask){
    uint32_t v=0;
    for(int j=0;j<m;++j)if(mask>>p[j]&1)v=(v<<4)|(p[j]+1u);
    return v;
}
long long ct[2][2][5]{};
void test(const Path& l,const Path& r,bool shared){
    auto& count=ct[n==4][shared];++count[0];
    const Path* q[]={&l,&r};
    int cells[8],rem[8],need[64];fill(need,need+64,-1);
    for(int t=0;t<8;++t){
        int i=w[t]/8;const auto &a=*q[i],&b=*q[i^1];
        int x=a.x[t],y=a.y[t],z=b.pos[t][x]<b.pos[t][y]?x:y;
        // Exact *marked* part of the full residual: intersection of suffixes
        // inclusive of the upper mover endpoint and upper opponent endpoint.
        rem[t]=a.suffix[t][x]&b.suffix[t][z];
        assert((rem[t]>>x&1)&&(rem[t]>>y&1));
        cells[t]=8*l.block[z]+r.block[z];
        int& prev=need[cells[t]];
        int val=parity[rem[t]]^i;
        if(prev>=0 && prev!=val){++count[1];return;}
        prev=val;
    }
    Key keys[16];int nk=0;
    auto id=[&](Key k){
        for(int j=0;j<nk;++j)if(keys[j]==k)return j;
        keys[nk]=k;return nk++;
    };
    unsigned graph[16]{};
    for(int t=0;t<8;++t){
        // This time compare the two ACTUAL marked orders, not history bits.
        auto node=[&](int h){
            return id({pack(l.p[h],rem[t]),pack(r.p[h],rem[t]),cells[t],w[t]/8});
        };
        int a=node(t),b=node(t+1);
        assert(a!=b);
        if(graph[b]>>a&1){++count[2];return;}
        graph[a]|=1u<<b;
    }
    for(int k=0;k<nk;++k)for(int j=0;j<nk;++j)
        if(graph[j]>>k&1)graph[j]|=graph[k];
    for(int k=0;k<nk;++k)if(graph[k]>>k&1){++count[3];return;}
    if(++count[4]<=2){
        cout<<"surviving relaxation: shape "<<tid<<" split "<<n<<" marked ";
        for(int j=0;j<m;++j)cout<<(int)l.p[0][j];
        cout<<'/';for(int j=0;j<m;++j)cout<<(int)r.p[0][j];cout<<'\n';
    }
}
int main(){
    for(int j=0;j<256;++j)parity[j]=__builtin_parity((unsigned)j);
    while(cin>>n){
        fill(cm,cm+2,0);fill(sz,sz+2,0);
        for(int& v:w){cin>>v;int i=v/8,c=v%8;cm[i]|=1<<c;sz[i]=max(sz[i],c+2);}
        for(int j=0;j<sz[0];++j)names[0][j]=j;
        bool internal=(cm[0]&(cm[0]>>1))||(cm[1]&(cm[1]>>1));
        auto identify=[&](auto&& self,int k,int used,int fresh)->void{
            if(k==sz[1]){
                m=fresh;assert(m<=8);
                auto a=paths(0),b=paths(1);
                for(const auto& l:a)for(const auto& r:b)test(l,r,internal||used);
                return;
            }
            for(int x=0;x<sz[0];++x)if(!(used>>x&1)){
                names[1][k]=x;self(self,k+1,used|(1<<x),fresh);
            }
            names[1][k]=fresh;self(self,k+1,used,fresh+1);
        };
        identify(identify,0,0,sz[0]);++tid;
    }
    for(int s=0;s<2;++s)for(int h=0;h<2;++h){
        auto& c=ct[s][h];
        assert(c[0]==c[1]+c[2]+c[3]+c[4]);
        cout<<(s?"4+4":"2+6")<<(h?" overlapping":" all-isolated")<<" :";
        for(auto x:c)cout<<' '<<x;cout<<'\n';
    }
}
'''
with TemporaryDirectory(prefix="irr8-audit-") as tmp:
    wd=Path(tmp)
    (wd/"audit.cpp").write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","audit.cpp","-o","audit"],cwd=wd,check=True)
    print("Columns: all layouts | parity contradiction | opposite strict inequalities |"
          " longer strict inequality cycle | survivors",flush=True)
    subprocess.run([str(wd/"audit")],cwd=wd,input="\n".join(lines)+"\n",
                   text=True,check=True,timeout=240)
```
