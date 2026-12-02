```python
from pathlib import Path
import subprocess, time

wd = Path("arm19_exact")
src = (wd/"graph.hpp").read_text()
orbit = src[src.index("struct Canon{"):src.index("inline string canon")]
orbit = orbit.replace("struct Canon{", "struct Orbit{").replace("const G &g;string best;", r'''
    const G &g; string first; int inv[26]={}, idx[26][26]={}, uf[32]={};
    int find(int i){while(i!=uf[i]){uf[i]=uf[uf[i]];i=uf[i];}return i;}
    void leaf(const array<int,26> &lab){
        string s=encode(g,lab.data());
        if(first.empty()){
            first=s;for(int i=0;i<g.n;i++)inv[lab[i]]=i;
        }else if(s==first){
            int perm[26];for(int i=0;i<g.n;i++)perm[i]=inv[lab[i]];
            for(int i=0;i<g.n;i++)for(U f=g.a[i]&(~1u<<i);f;f&=f-1){
                int j=low(f),x=find(idx[i][j]),y=find(idx[perm[i]][perm[j]]);
                if(x!=y)uf[max(x,y)]=min(x,y);
            }
        }
    }
''').replace("string s=encode(g,col.data());if(best.empty() || s<best)best=move(s);return;",
             "leaf(col);return;").replace("string run(){", r'''
    U run(){
        auto es=g.edges();assert(es.size()<32);
        for(int i=0;i<(int)es.size();i++){
            auto [u,v]=es[i];idx[u][v]=idx[v][u]=i;uf[i]=i;
        }
''').replace("rec(col,m);return best;",r'''
        rec(col,m);
        U reps=0;for(int i=0;i<(int)es.size();i++)if(find(i)==i)reps|=1u<<i;
        return reps;''')
assert "leaf(col)" in orbit
(wd/"orbit.hpp").write_text('#pragma once\n#include "graph.hpp"\n'+orbit)
(wd/"inventory.cpp").write_text(r'''
#include "orbit.hpp"
int main(){
    vector<G> A[20];
    int known[]={1,4,19,114,839,7618,83134,1059165};
    long long prev=0;
    for(int n=5;n<=19;n+=2){
        ifstream fc("c"+to_string(n-1)+".txt");assert(fc);
        ofstream fo("i"+to_string(n)+".txt");assert(fo);
        int id[26];for(int i=0;i<26;i++)id[i]=i;
        long long ct[3]={},ec[3]={};
        auto emit=[&](G g,int kind){
            assert(g.n==n);int p=g.port();
            for(int i=0;i<n;i++)assert(pop(g.a[i])==3-(i==p));
            U r=Orbit{g}.run();assert(r);
            fo<<encode(g,id)<<" "<<hex<<r<<dec<<"\n";
            if(n<19)A[n].push_back(g);
            ct[kind]++;ec[kind]+=pop(r);
        };
        string s;
        while(fc>>s){
            G h=decode(s);auto es=h.edges();
            for(U r=Orbit{h}.run();r;r&=r-1){
                G g=h;subdiv(g,es[low(r)]);emit(g,0);
            }
        }
        for(const G &h:A[n-2])emit(triangle(h),1);
        for(const G &h:A[n-4])emit(diamondArm(h),2);
        cout<<n<<" arms by simple kernel, port triangle, pendant diamond: "
            <<ct[0]<<" "<<ct[1]<<" "<<ct[2]<<"; internal edge orbits: "
            <<ec[0]<<" "<<ec[1]<<" "<<ec[2]<<endl;
        assert(ct[0]+ct[1]+ct[2]==known[(n-5)/2]);
        if(n<19)prev+=ec[0]+ec[1]+ec[2];
    }
    cout<<"edge orbits through order 17: "<<prev<<endl;
    assert(prev==2044097);
}
''')
subprocess.run(["g++","-std=c++17","-O3","inventory.cpp","-o","inventory"],cwd=wd,check=True)
t=time.monotonic()
p=subprocess.run(["./inventory"],cwd=wd,capture_output=True,text=True,timeout=265)
print(p.stdout,p.stderr,"exit",p.returncode,"seconds",round(time.monotonic()-t,2))
```
