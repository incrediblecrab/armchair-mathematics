```python
from pathlib import Path
import shutil
import subprocess
import time

out = Path("ht25-n4rgu78p")
assert (out / "optimal.jsonl.gz").is_file()
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler for the triangulation generator"

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;

using Face = array<unsigned char,3>;
static_assert(sizeof(Face)==3);
struct Tri { Face f[24]; };
struct Map {
    int n, deg[14]{}, rot[2][14][14]{}, nb[14][14]{};
    Map(int n_,const Tri &t):n(n_) {
        for(int i=0;i<2*n-4;i++) for(int j=0;j<3;j++){
            int u=t.f[i][j],v=t.f[i][(j+1)%3],w=t.f[i][(j+2)%3];
            nb[u][deg[u]++]=v; rot[0][u][v]=w; rot[1][u][w]=v;
        }
    }
    string canonical() const {
        int low=1000000,flags[144][3],nf=0;
        for(int a=0;a<n;a++) for(int j=0;j<deg[a];j++) for(int r=0;r<2;r++){
            int b=nb[a][j],c=rot[r][a][b],d=rot[1-r][a][b];
            int sig=(((deg[a]*16+deg[b])*16+deg[c])*16+deg[d]);
            if(sig<low){low=sig;nf=0;}
            if(sig==low){flags[nf][0]=a;flags[nf][1]=b;flags[nf++][2]=r;}
        }
        unsigned char best[100],buf[100]; int len=7*n-12;
        bool have=false;
        for(int k=0;k<nf;k++){
            int id[14],q[14],parent[14],tail=1,z=0;
            fill(id,id+n,-1);
            int a=flags[k][0],r=flags[k][2]; id[a]=0;q[0]=a;parent[0]=flags[k][1];
            for(int i=0;i<tail;i++){
                int u=q[i],v=parent[i];
                do{
                    if(id[v]<0){id[v]=tail;q[tail]=v;parent[tail++]=u;}
                    buf[z++]=id[v]; v=rot[r][u][v];
                }while(v!=parent[i]);
                buf[z++]=15;
            }
            if(z!=len||tail!=n) throw runtime_error("invalid map traversal");
            if(!have || lexicographical_compare(buf,buf+len,best,best+len)){
                copy(buf,buf+len,best);have=true;
            }
        }
        return string((char*)best,len);
    }
};
const int known[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566,339722};
string file(int n){return "tri"+to_string(n)+".bin";}
void save(int n,const vector<Tri>&level){
    string tmp=file(n)+".part";
    ofstream s(tmp,ios::binary|ios::trunc);
    for(const Tri &t:level) s.write((const char*)t.f,3*(2*n-4));
    s.close(); if(!s || rename(tmp.c_str(),file(n).c_str())) throw runtime_error("write");
}
vector<Tri> load(int n){
    ifstream s(file(n),ios::binary);
    vector<Tri> v(known[n]);
    for(Tri &t:v) if(!s.read((char*)t.f,3*(2*n-4))) throw runtime_error("read");
    if(s.peek()!=EOF) throw runtime_error("unexpected record");
    return v;
}
int main(int argc,char**argv){
    int stop=stoi(argv[1]);
    Tri base{}; base.f[0]={0,1,2};base.f[1]={0,3,1};base.f[2]={0,2,3};base.f[3]={1,3,2};
    if(!ifstream(file(4),ios::binary)) save(4,{base});
    for(int n=4;n<stop;n++){
        if(ifstream(file(n+1),ios::binary)) continue;
        auto start=chrono::steady_clock::now();
        auto level=load(n); vector<Tri> next; next.reserve(known[n+1]);
        unordered_set<string> seen;seen.reserve(known[n+1]*5/4);
        for(const Tri &t:level){
            Map m(n,t);
            int incident[14][14]{};
            for(int f=0;f<2*n-4;f++) for(int j=0;j<3;j++)
                incident[t.f[f][j]][t.f[f][(j+1)%3]]=f;
            for(int a=0;a<n;a++) for(int j=0;j<m.deg[a];j++){
                int b=m.nb[a][j],block[4]={b};
                for(int l=1;l<4;l++) block[l]=m.rot[0][a][block[l-1]];
                // Invert deletion of a minimum-degree vertex: fill its
                // 3-, 4- or 5-gon by a fan. Outside diagonals do not cross,
                // so some corner has no conflicting fan diagonal.
                for(int tlen=2;tlen<=4 && tlen<=m.deg[a];tlen++){
                    int d=tlen+1,e=block[tlen-1];
                    bool ok=true;
                    for(int i=0;i<n;i++){
                        int di=m.deg[i]+(i==a)*(3-tlen)+(i==b)+(i==e);
                        if(di<d){ok=false;break;}
                    }
                    if(!ok) continue;
                    Tri child=t;
                    for(int h=0;h<tlen-1;h++){
                        auto &f=child.f[incident[a][block[h]]];
                        for(auto &v:f) if(v==a) v=n;
                    }
                    child.f[2*n-4]={(unsigned char)a,(unsigned char)b,(unsigned char)n};
                    child.f[2*n-3]={(unsigned char)a,(unsigned char)n,(unsigned char)e};
                    if(seen.insert(Map(n+1,child).canonical()).second) next.push_back(child);
                }
            }
        }
        if((int)next.size()!=known[n+1]){
            cerr<<"count mismatch at "<<n+1<<": "<<next.size()<<" vs "<<known[n+1]<<endl;return 1;
        }
        save(n+1,next);
        cout<<"dual order "<<n+1<<" triangulations "<<next.size()<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
    }
}
'''
(out / "duals.cc").write_text(src)
subprocess.run([cc, "-O3", "-std=c++17", "duals.cc", "-o", "duals"], cwd=out, check=True)
try:
    subprocess.run(["./duals", "14"], cwd=out, timeout=278, check=True)
except subprocess.TimeoutExpired:
    print("Time slice ended; only atomically completed triangulation levels count.")
print("completed levels", sorted(p.name for p in out.glob("tri*.bin")), flush=True)
```
