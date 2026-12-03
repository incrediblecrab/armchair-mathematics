```python
import subprocess, tempfile, time
from pathlib import Path
from collections import Counter
import hashlib, zlib, base64, json

# At heights 0 and 1, companion columns generate the cone before the
# skew-column inequalities are imposed. Complete its generators exactly
# as each skew-column inequality is added; no width cutoff.
cpp=r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using V=array<int,100>;
int p,q,r,nraw,nold,nall,id[9][9]{};
struct RawLess {
    bool operator()(const V&a,const V&b) const {
        return lexicographical_compare(a.begin(),a.begin()+nraw,b.begin(),b.begin()+nraw);
    }
};
int a(const V&x,int i,int j){
    if(j>i || j==8) return 0;
    if(j>=3) return x[id[i][j]];
    if(i<=2){
        if(i!=j) return 0;
        int m=0;for(int u=3;u<=8;u++)m+=x[id[u][3]];
        return m-x[0];
    }
    return ((j==1 && i==p)||(j==2 && i==q))?x[0]:0;
}
V expand(V x){
    int n=nraw;
    x[n++]=a(x,r,3)-x[0];
    x[n++]=a(x,1,1);
    for(int j=4;j<=7;j++)for(int i=j;i<=8;i++){
        int v=0;
        for(int t=1;t<i;t++)v+=a(x,t,j-1);
        for(int t=1;t<=i;t++)v-=a(x,t,j);
        x[n++]=v;
    }
    nold=n;
    for(int i=4;i<=8;i++)for(int j=1;j<=i;j++){
        int v=x[i-3];
        for(int t=1;t<j;t++)v+=a(x,i-1,t);
        for(int t=1;t<=j;t++)v-=a(x,i,t);
        x[n++]=v;
    }
    nall=n;
    if(n>100)throw runtime_error("capacity");
    return x;
}
int deg(const V&x){int k=0;for(int i=0;i<nraw;i++)k+=x[i];return k;}
bool reduces(const V&u,const V&v,int cut,int sign){
    if(sign*u[cut]>sign*v[cut])return false;
    for(int i=0;i<cut;i++)if(u[i]>v[i])return false;
    return true;
}
vector<V> impose(const vector<V>&old,int cut){
    if(all_of(old.begin(),old.end(),[&](const V&x){return x[cut]>=0;}))return old;
    map<int,set<V,RawLess>> todo;
    for(auto x:old)todo[deg(x)].insert(x);
    vector<V> pos,neg,zero;
    while(!todo.empty()){
        auto it=todo.begin();
        auto batch=move(it->second); todo.erase(it);
        for(auto &x:batch){
            int f=x[cut],s=f<0?-1:1;
            auto &same=f<0?neg:pos, &opp=f<0?pos:neg;
            bool red=false;
            for(auto &u:zero)if(reduces(u,x,cut,s)){red=true;break;}
            if(!red && f) for(auto &u:same)if(reduces(u,x,cut,s)){red=true;break;}
            if(red)continue;
            if(!f){zero.push_back(x);continue;}
            for(const V&y:opp)if(x[0]+y[0]<=1){
                V t{};for(int i=0;i<nall;i++)t[i]=x[i]+y[i];
                todo[deg(t)].insert(t);
            }
            same.push_back(x);
        }
    }
    pos.insert(pos.end(),zero.begin(),zero.end());
    return pos;
}
int main(int argc,char**argv){
    p=atoi(argv[1]);q=atoi(argv[2]);r=atoi(argv[3]);
    nraw=6;
    for(int i=3;i<=8;i++)for(int j=3;j<=min(i,7);j++)id[i][j]=nraw++;
    vector<V> basis;
    for(int j=1;j<=5;j++){V x{};x[j]=1;basis.push_back(expand(x));}
    // One exceptional column with first entries p,q,r; ordinary
    // columns with first entries 1,2,u, 3<=u<=r.
    for(int mask=0;mask<256;mask++){
        vector<int> c;
        for(int i=1;i<=8;i++)if(mask&(1<<(i-1)))c.push_back(i);
        if(c.size()<3 || c.size()>7)continue;
        bool exc=c[0]==p && c[1]==q && c[2]==r;
        if(!exc && !(c[0]==1 && c[1]==2 && c[2]<=r))continue;
        V x{};x[0]=exc;
        for(int j=3;j<=(int)c.size();j++)x[id[c[j-1]][j]]++;
        basis.push_back(expand(x));
    }
    for(int cut=nold;cut<nall;cut++)basis=impose(basis,cut);
    for(auto &x:basis){
        for(int i=0;i<nall;i++)if(x[i]<0)throw runtime_error("slack");
        int L[9]{},M[9]{},N[9]{};
        for(int i=7;i>=1;i--)L[i]=L[i+1]+(i<3?0:x[i-2]);
        for(int i=1;i<=8;i++){
            N[i]=L[i];
            for(int j=1;j<=i;j++){int t=a(x,i,j);M[j]+=t;N[i]+=t;}
        }
        cout<<x[0];
        for(int i=1;i<=8;i++)cout<<' '<<L[i];
        for(int i=1;i<=8;i++)cout<<' '<<M[i];
        for(int i=1;i<=8;i++)cout<<' '<<N[i];
        cout<<'\n';
    }
}
'''
def count4(L,M,N):
    g=[[0]*u for u in N]
    cells=[(i,j) for i in range(8) for j in range(N[i]-1,L[i]-1,-1)]
    used=[0]*8
    ans=0
    def visit(t):
        nonlocal ans
        if t==len(cells):
            ans+=1; return
        i,j=cells[t]
        low=1+(g[i-1][j] if i else 0)
        high=g[i][j+1] if j+1<N[i] else i+1
        for v in range(low,high+1):
            k=v-1
            if used[k]==M[k] or (k and used[k]==used[k-1]): continue
            g[i][j]=v;used[k]+=1
            visit(t+1)
            used[k]-=1;g[i][j]=0
            if ans>=4:return
    visit(0)
    return ans
with tempfile.TemporaryDirectory(prefix="flag_hilbert_") as tmp:
    path=Path(tmp);(path/"hb.cpp").write_text(cpp)
    exe=str(path/"hb")
    subprocess.run(["g++","-O3","-std=c++17",str(path/"hb.cpp"),"-o",exe],check=True)
    data=[]
    for f in [(4,5,6),(4,5,7),(4,5,8),(5,6,7),(5,6,8)]:
        start=time.monotonic()
        out=subprocess.run([exe,*map(str,f)],text=True,capture_output=True,timeout=44,check=True)
        raw=[tuple(map(int,t.split())) for t in out.stdout.splitlines()]
        unique=[sorted({b[1:] for b in raw if b[0]==h}) for h in (0,1)]
        for b in unique[0]+unique[1]:
            assert sum(b[:8])+sum(b[8:16])==sum(b[16:])
            assert all(b[t+i]>=b[t+i+1] for t in (0,8,16) for i in range(7))
        hist=Counter(count4(b[:8],b[8:16],b[16:]) for b in unique[1])
        print("flag",f,"unscreened array generators h=0,1",tuple(sum(a[0]==h for a in raw) for h in (0,1)),
              "projected",tuple(map(len,unique)),"base counts (4=capped)",dict(hist),
              "sec",round(time.monotonic()-start,2),flush=True)
        # Encode projections sparsely by gaps of each input and output.
        # N8 is determined by the size equation; all gaps are nonnegative.
        data.append([[bytes(b[s+i]-b[s+i+1] for s in (0,8,16) for i in range(7)).hex() for b in group] for group in unique])
    packed=zlib.compress(json.dumps(data,separators=(',',':')).encode(),9)
    print("lossless projected generator certificate (ordered flags; h=0,1; hex gaps, zlib/base85):")
    print(base64.b85encode(packed).decode())
```
