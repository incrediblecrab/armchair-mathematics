```python
from pathlib import Path
import tempfile, subprocess, hashlib
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="threehub-"))
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using Tri = array<int,3>;
struct Sphere {
    int n;
    vector<Tri> f;
};
struct Rotation {
    int d[12]{}, cyc[12][12]{}, pos[12][12]{};
    Rotation(const Sphere& s) {
        int succ[12][12];
        for(auto& row:succ) fill(row,row+12,-1);
        for(Tri f:s.f) for(int j=0;j<3;j++){
            int v=f[j], a=f[(j+1)%3], b=f[(j+2)%3];
            assert(succ[v][a]<0);
            succ[v][a]=b; d[v]++;
        }
        for(int v=0;v<s.n;v++){
            int a=0;
            while(succ[v][a]<0) ++a;
            int first=a;
            for(int j=0;j<d[v];j++){
                assert(j==0 || a!=first);
                cyc[v][j]=a; pos[v][a]=j; a=succ[v][a]; assert(a>=0);
            }
            assert(a==first);
        }
    }
};
// A directed root edge and choice of orientation determine a BFS labeling.
// Keep the least rotation-system encoding, restricting to invariant root types.
string canonical(const Sphere& s){
    Rotation r(s);
    int typ=1000;
    for(int v=0;v<s.n;v++) for(int j=0;j<r.d[v];j++)
        typ=min(typ,16*r.d[v]+r.d[r.cyc[v][j]]);
    string best;
    for(int v=0;v<s.n;v++) for(int j=0;j<r.d[v];j++){
        if(16*r.d[v]+r.d[r.cyc[v][j]]!=typ) continue;
        for(int dir:{1,-1}){
            int id[12], q[12], start[12], end=1;
            fill(id,id+12,-1); id[v]=0; q[0]=v; start[v]=j;
            string code; code.reserve(80);
            for(int t=0;t<end;t++){
                int u=q[t], k=start[u]; code.push_back(r.d[u]);
                for(int l=0;l<r.d[u];l++){
                    int w=r.cyc[u][k];
                    if(id[w]<0){
                        id[w]=end; q[end++]=w; start[w]=r.pos[w][u];
                    }
                    code.push_back(id[w]);
                    k+=dir; if(k<0) k+=r.d[u]; if(k==r.d[u]) k=0;
                }
            }
            assert(end==s.n);
            if(best.empty() || code<best) best=code;
        }
    }
    return best;
}
vector<Sphere> grow(const vector<Sphere>& old){
    unordered_set<string> seen;
    vector<Sphere> out;
    for(const Sphere& s:old){
        Rotation r(s);
        for(int v=0;v<s.n;v++) for(int lo=0;lo<r.d[v];lo++)
        for(int hi=lo+1;hi<r.d[v];hi++){
            Sphere g=s; int h=g.n++;
            for(Tri& f:g.f) for(int j=0;j<3;j++) if(f[j]==v){
                int k=r.pos[v][f[(j+1)%3]];
                if(lo<=k && k<hi) f[j]=h;
                break;
            }
            g.f.push_back({v,r.cyc[v][lo],h});
            g.f.push_back({v,h,r.cyc[v][hi]});
            if(seen.insert(canonical(g)).second) out.push_back(move(g));
        }
    }
    return out;
}
int main(int argc,char** argv){
    vector<Sphere> spheres={{4,{{0,1,2},{0,3,1},{0,2,3},{1,3,2}}}};
    int expected[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595};
    for(int n=5;n<=12;n++){
        spheres=grow(spheres);
        cout<<"sphere order "<<n<<": "<<spheres.size()<<endl;
        assert(int(spheres.size())==expected[n]);
    }
    set<string> disks;
    long long apices=0, oriented=0;
    for(const Sphere& s:spheres){
        Rotation r(s);
        for(int v=0;v<12;v++) if(r.d[v]==8){
            ++apices;
            for(int start=0;start<8;start++) for(int dir:{-1,1}){
                ++oriented;
                int id[12]; fill(id,id+12,-1);
                for(int j=0;j<8;j++) id[r.cyc[v][(start+dir*j+8)%8]]=j;
                vector<int> hubs;
                for(int u=0;u<12;u++) if(u!=v && id[u]<0) hubs.push_back(u);
                assert(hubs.size()==3);
                string best;
                do {
                    for(int i=0;i<3;i++) id[hubs[i]]=8+i;
                    vector<Tri> fs;
                    for(Tri f:s.f) if(find(f.begin(),f.end(),v)==f.end()){
                        for(int& a:f) a=id[a];
                        sort(f.begin(),f.end()); fs.push_back(f);
                    }
                    assert(fs.size()==12); sort(fs.begin(),fs.end());
                    string key;
                    for(Tri f:fs) for(int a:f) key.push_back(a);
                    if(best.empty() || key<best) best=key;
                }while(next_permutation(hubs.begin(),hubs.end()));
                disks.insert(best);
            }
        }
    }
    cout<<"degree-eight deletions "<<apices<<", oriented before dedup "<<oriented<<endl;
    ofstream out(argv[1],ios::binary);
    int all[4]{}, legal[4]{};
    for(const string& key:disks){
        bool e[11][11]{};
        for(int i=0;i<36;i+=3) for(int j=i;j<i+3;j++) for(int k=j+1;k<i+3;k++)
            e[int(key[j])][int(key[k])]=true;
        int m=0; for(auto& row:e) m+=count(row,row+11,true);
        assert(m==22);
        int p=e[8][9]+e[8][10]+e[9][10]; all[p]++;
        if(e[1][6] || e[1][7] || e[2][6] || e[3][5] || e[3][6]) continue;
        legal[p]++;
        if(p){out.put(p); out.write(key.data(),36);}
    }
    assert(out.good());
    for(int p=0;p<=3;p++) cout<<"hub edges "<<p<<": all "<<all[p]<<", legal "<<legal[p]<<endl;
}
'''
(work/"gen.cpp").write_text(src)
subprocess.run(["c++","-std=c++17","-O3","gen.cpp","-o","gen"],cwd=work,check=True)
subprocess.run(["./gen","disks.bin"],cwd=work,check=True,timeout=240)
data = (work/"disks.bin").read_bytes()
assert len(data)%37 == 0
print("workspace",work)
print("records by pattern",dict(sorted(Counter(data[::37]).items())))
print("sha256",hashlib.sha256(data).hexdigest())
```
