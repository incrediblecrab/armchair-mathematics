```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess, shutil, importlib.util
print("Canonical-label tools:", {s: bool(importlib.util.find_spec(s)) for s in
      ("rdkit", "sage", "networkit", "rustworkx")}, flush=True)

work = Path(mkdtemp(prefix="ht-port-search-", dir=".")).resolve()
source = r'''
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#include <cassert>
using namespace std;
using Face = array<int,3>;
struct Tri { int n; vector<Face> f; };
const int M=14;
struct Rotation {
    int s[M][M]{}, r[M][M]{}, d[M]{};
    Rotation(const Tri& t) {
        for(auto f:t.f) for(int j=0;j<3;j++){
            int a=f[j], b=f[(j+1)%3], c=f[(j+2)%3];
            s[a][b]=c; r[a][0]=b; ++d[a];
        }
        for(int a=0;a<t.n;a++) for(int j=1;j<d[a];j++)
            r[a][j]=s[a][r[a][j-1]];
    }
};
string canon(const Tri& t,const Rotation& z){
    int md=*min_element(z.d,z.d+t.n), nd=M;
    for(int a=0;a<t.n;a++) if(z.d[a]==md)
        for(int j=0;j<md;j++) nd=min(nd,z.d[z.r[a][j]]);
    string best;
    for(int a=0;a<t.n;a++) if(z.d[a]==md)
        for(int j=0;j<md;j++) if(z.d[z.r[a][j]]==nd)
            for(int step:{-1,1}){
                int lab[M],q[M],start[M],tail=1;
                fill(lab,lab+t.n,-1); lab[a]=0; q[0]=a; start[0]=j;
                string out; out.reserve(7*t.n); bool worse=false;
                for(int h=0;h<tail&&!worse;h++){
                    int v=q[h], p=start[h], d=z.d[v];
                    out+=char(d);
                    for(int k=0;k<d;k++,p=(p+step+d)%d){
                        int w=z.r[v][p];
                        if(lab[w]<0){
                            lab[w]=tail; q[tail]=w;
                            int i=0; while(z.r[w][i]!=v) ++i;
                            start[tail++]=i;
                        }
                        out+=char(lab[w]);
                    }
                    worse=!best.empty() && out.compare(0,out.size(),best,0,out.size())>0;
                }
                if(!worse&&(best.empty()||out<best)) best=out;
            }
    return best;
}
void write_dual(const Tri& t,ofstream& out,int& eligible,int& deletions){
    int a[24][24]{}, first[M][M];
    for(auto &row:first) fill(row,row+M,-1);
    int n=t.f.size();
    for(int i=0;i<n;i++) for(int j=0;j<3;j++){
        int x=t.f[i][j], y=t.f[i][(j+1)%3]; if(x>y) swap(x,y);
        if(first[x][y]<0) first[x][y]=i;
        else {int h=first[x][y]; a[i][h]=a[h][i]=1;}
    }
    unsigned long long tr[24][24]{};
    int nt=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) if(a[i][j])
        for(int k=j+1;k<n;k++) if(a[i][k]&&a[j][k]){
            auto bit=1ULL<<nt++;
            tr[i][j]|=bit; tr[i][k]|=bit; tr[j][k]|=bit;
        }
    int cnt=0, buf=0,bits=0;
    string g(1,char(63+n));
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
        cnt+=a[i][j] && tr[i][j]==(1ULL<<nt)-1;
        buf=2*buf+a[i][j];
        if(++bits==6){g+=char(63+buf);buf=bits=0;}
    }
    if(bits) g+=char(63+(buf<<(6-bits)));
    out<<g<<'\n'; eligible+=(cnt>0); deletions+=cnt;
}
int main(){
    vector<Tri> level{{4,{{0,1,2},{0,3,1},{0,2,3},{1,3,2}}}};
    for(int n=4;n<=13;n++){
        ofstream out("poly"+to_string(2*n-4)+".g6");
        int eligible=0,deletions=0;
        for(auto& t:level) write_dual(t,out,eligible,deletions);
        if(!out) return 1;
        out.close();
        cout<<"polyhedral order "<<2*n-4<<": "<<level.size()
            <<" cores, "<<eligible<<" eligible, "<<deletions
            <<" eligible labeled-edge deletions"<<endl;
        if(n==13) break;
        unordered_set<string> seen;
        vector<Tri> next;
        for(const auto& t:level){
            Rotation z(t);
            for(int v=0;v<n;v++) for(int j=0;j<z.d[v];j++)
                for(int k=1;k<=3 && 2*k<=z.d[v];k++){
                    int a=z.r[v][j], b=z.r[v][(j+k)%z.d[v]];
                    bool minok=true;
                    for(int x=0;x<n;x++) if(x!=v && z.d[x]+(x==a||x==b)<k+2)
                        minok=false;
                    if(!minok) continue;
                    bool moved[M]{};
                    for(int h=0;h<k;h++) moved[z.r[v][(j+h)%z.d[v]]]=true;
                    Tri u=t; ++u.n;
                    for(auto &f:u.f) for(int h=0;h<3;h++)
                        if(f[h]==v && moved[f[(h+1)%3]]) {f[h]=n;break;}
                    u.f.push_back({v,a,n}); u.f.push_back({v,n,b});
                    Rotation zz(u);
                    if(seen.insert(canon(u,zz)).second) next.push_back(move(u));
                }
        }
        level.swap(next);
    }
}
'''
(work/"dualgen.cpp").write_text(source)
cxx = shutil.which("c++") or shutil.which("g++")
subprocess.run([cxx, "-O3", "-std=c++17", "dualgen.cpp", "-o", "dualgen"],
               cwd=work, check=True, timeout=40)
print("Task directory:", work.name, flush=True)
subprocess.run(["./dualgen"], cwd=work, check=True, timeout=235)
```
