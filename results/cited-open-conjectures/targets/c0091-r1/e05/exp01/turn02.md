```python
from pathlib import Path
import itertools, json, subprocess
import numpy as np

W = Path("/tmp/k5_fourport_iifmr38u")
F = json.loads((W/"frags.json").read_text())

# Pattern order: four local terminal colours, then their four opposite-end colours.
def patterns(s=()):
    if len(s) == 8:
        yield s
        return
    for a in range(min(5, max(s, default=-1)+2)):
        if len(s) >= 4 and a == s[len(s)-4]:
            continue
        yield from patterns(s+(a,))
P = list(patterns())
(W/"patterns.json").write_text(json.dumps(P,separators=(",",":")))
with (W/"input").open("w") as f:
    print(len(P),file=f)
    for p in P:
        print(*p,file=f)
    print(len(F),file=f)
    for n,E,T in F:
        print(n,len(E),*T,*(x for e in E for x in e),file=f)

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <unordered_set>
#include <utility>
#include <vector>
using namespace std;

int rawid[390625], canonid[390625], n, t[4], q, np, color[32];
vector<int> adj[32], earlier[32], order;
vector<pair<int,int>> check[32];
vector<unsigned char> row;
unordered_set<uint32_t> seen;

void emit(){
    int own=0, m[4];
    for(int i=0;i<4;i++){
        int v=t[i], a=color[adj[v][0]], b=color[adj[v][1]];
        own=5*own+color[v];
        m[i]=a==b ? ((1<<q)-1) & ~((1<<a)|(1<<color[v])) : (1<<a)|(1<<b);
    }
    uint32_t key=own;
    for(int x:m) key=(key<<5)|x;
    if(!seen.insert(key).second) return;
    for(int A=m[0];A;A&=A-1)
    for(int B=m[1];B;B&=B-1)
    for(int C=m[2];C;C&=C-1)
    for(int D=m[3];D;D&=D-1){
        int k=((((own*5+__builtin_ctz(A))*5+__builtin_ctz(B))*5+
                 __builtin_ctz(C))*5+__builtin_ctz(D));
        int id=rawid[k];
        assert(id>=0);
        row[id]=1;
    }
}
void dfs(int i,int used){
    if(i==n){emit();return;}
    int v=order[i], m=(1<<min(q,used+1))-1;
    for(int u:earlier[v]) m &= ~(1<<color[u]);
    for(auto ab:check[v]){
        int a=color[ab.first], b=color[ab.second];
        m &= a==b ? ~(1<<a) : (1<<a)|(1<<b);
    }
    while(m){
        int a=__builtin_ctz(m);m&=m-1;
        color[v]=a;dfs(i+1,max(used,a+1));
    }
}
void prepare(){
    order.assign(t,t+4);
    int pos[32];
    fill(pos,pos+n,-1);
    for(int i=0;i<4;i++) pos[t[i]]=i;
    while(int(order.size())<n){
        int best=-1,score=-1;
        for(int v=0;v<n;v++) if(pos[v]<0){
            int s=0;
            for(int w:adj[v]){
                s+=3*(pos[w]>=0);
                if(adj[w].size()!=3) continue;
                int h=0;
                for(int u:adj[w]) h+=(pos[u]>=0);
                s+=h==2 ? 5 : h;
            }
            if(s>score) best=v,score=s;
        }
        pos[best]=order.size();order.push_back(best);
    }
    for(int v=0;v<n;v++){
        for(int u:adj[v]) if(pos[u]<pos[v]) earlier[v].push_back(u);
        if(adj[v].size()==3){
            auto a=adj[v];
            sort(a.begin(),a.end(),[&](int x,int y){return pos[x]<pos[y];});
            check[a[2]].push_back({a[0],a[1]});
        }
    }
}
int main(){
    ifstream in("input");
    ofstream out("tables.bin",ios::binary);
    in>>np;
    fill(canonid,canonid+390625,-1);
    for(int j=0;j<np;j++){
        int k=0;
        for(int i=0,a;i<8;i++){in>>a;k=k*5+a;}
        canonid[k]=j;
    }
    for(int k=0;k<390625;k++){
        int digits[8],x=k, lbl[5]={-1,-1,-1,-1,-1}, cnt=0, h=0;
        for(int i=7;i>=0;i--) digits[i]=x%5,x/=5;
        for(int a:digits){
            if(lbl[a]<0) lbl[a]=cnt++;
            h=5*h+lbl[a];
        }
        rawid[k]=canonid[h];
    }
    int nf;in>>nf;
    for(int f=0;f<nf;f++){
        int ne;in>>n>>ne;
        for(int &v:t) in>>v;
        for(int v=0;v<n;v++) adj[v].clear(),earlier[v].clear(),check[v].clear();
        for(int i=0,a,b;i<ne;i++){in>>a>>b;adj[a].push_back(b);adj[b].push_back(a);}
        prepare();
        for(q=4;q<=5;q++){
            seen.clear();row.assign(np,0);dfs(0,0);
            out.write(reinterpret_cast<const char*>(row.data()),np);
        }
    }
    assert(in && out);
}
'''
(W/"tables.cpp").write_text(cpp)
subprocess.run(["g++","-std=c++17","-O3","tables.cpp","-o","tables"],cwd=W,check=True)
subprocess.run(["./tables"],cwd=W,check=True)
A = np.fromfile(W/"tables.bin",dtype=np.uint8).reshape(len(F),2,len(P))
assert np.all(A[:,0] <= A[:,1])
square = np.array([
    all(p[i]!=p[(i+1)%4] and len({p[(i-1)%4],p[(i+1)%4],p[i+4]})==2
        for i in range(4)) for p in P])
for j,q in enumerate([4,5]):
    eligible = np.array([max(p)<q for p in P])
    assert np.array_equal(A[0,j],square & eligible)
    S = A[:,j].sum(axis=1)
    mono = np.array([len(set(p[:4]))==1 for p in P])
    strong = (S>0) & (A[:,j,~mono].sum(axis=1)==0)
    print("q",q,"proper pattern universe",int(eligible.sum()),
          "nonempty",int((S>0).sum()),"square",int(S[0]),
          "positive size range",(int(S[S>0].min()),int(S.max())),
          "all-four-equal forcing fragment IDs",np.flatnonzero(strong).tolist())
    print("smallest distinct positive sizes and frequencies",
          [(int(x),int((S==x).sum())) for x in np.unique(S[S>0])[:16]])
print("locally five-feasible but four-infeasible IDs",
      np.flatnonzero((A[:,1].sum(1)>0)&(A[:,0].sum(1)==0)).tolist())
```
