```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="egz11_"))
print("WORK =", work, flush=True)
compiler = next((shutil.which(c) for c in ("g++", "clang++", "c++") if shutil.which(c)), None)
print("compiler =", compiler, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using B = vector<int>;
int p3[]={1,3,9,27,81,243,729,2187};
uint16_t addt[2187][2187], negv[2187];
unsigned char one[2187],two[2187],wt[2187],dig[2187][7];
uint64_t mix64(uint64_t x){
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
void init(){
    for(int x=0;x<2187;x++){
        for(int i=0;i<7;i++){
            int t=dig[x][i]=x/p3[i]%3;
            one[x]+=t==1; two[x]+=t==2;
            negv[x]+=(3-t)%3*p3[i];
        }
        wt[x]=one[x]+2*two[x];
    }
    for(int x=1;x<2187;x++){
        for(int y=0;y<2187;y++)
            addt[x][y]=3*addt[x/3][y/3]+(x%3+y%3)%3;
    }
    // The recurrence above also uses row zero, the identity permutation.
}
struct Code{ B rows; vector<unsigned char> templ; };
struct Obj{
    vector<unsigned char> cnt;
    vector<int> supp;
};
Obj object(const B& rows){
    int d=rows.size();
    Obj o; o.cnt.resize(p3[d]);
    for(int i=0;i<d;i++) o.cnt[p3[i]]++;
    for(int j=0;j<7;j++){
        int a=0;
        for(int i=0;i<d;i++) a+=dig[rows[i]][j]*p3[i];
        o.cnt[a]++;
    }
    for(int x=1;x<p3[d];x++) if(o.cnt[x]) o.supp.push_back(x);
    return o;
}
vector<unsigned char> gettempl(const Obj& o,int d){
    vector<int> span={0}; vector<char> in(p3[d]); in[0]=1;
    for(int i=0;i<d;i++){
        int best=-100000,b=-1;
        for(int z:o.supp) if(!in[z]){
            int mates=0,occ=0;
            for(int y:o.supp)
                mates+=o.cnt[y]==o.cnt[z] && o.cnt[negv[y]]==o.cnt[negv[z]];
            for(int x:span)
                occ+=o.cnt[addt[x][z]]+o.cnt[addt[x][negv[z]]];
            int sc=20*occ-mates;
            if(sc>best){best=sc;b=z;}
        }
        assert(b>=0);
        int n=span.size();
        for(int s:{b,(int)negv[b]}) for(int j=0;j<n;j++){
            int u=addt[s][span[j]]; in[u]=1; span.push_back(u);
        }
    }
    vector<unsigned char> t;
    for(int s:span)t.push_back(o.cnt[s]);
    return t;
}
bool equiv(const vector<unsigned char>& t,const Obj& o,int d,int step,int *images){
    if(step==d)return true;
    int n=p3[step];
    for(int z:o.supp){
        if(t[n]!=o.cnt[z] || t[2*n]!=o.cnt[negv[z]])continue;
        bool inside=false;
        for(int j=0;j<n;j++)if(images[j]==z){inside=true;break;}
        if(inside)continue;
        bool ok=true;
        for(int j=0;j<n;j++){
            int a=images[n+j]=addt[z][images[j]];
            int b=images[2*n+j]=addt[negv[z]][images[j]];
            if(t[n+j]!=o.cnt[a] || t[2*n+j]!=o.cnt[b]){ok=false;break;}
        }
        if(ok && equiv(t,o,d,step+1,images))return true;
    }
    return false;
}
int main(int argc,char**argv){
    int lo=stoi(argv[1]), hi=stoi(argv[2]);
    for(int y=0;y<2187;y++)addt[0][y]=y;
    init();
    vector<B> parents;
    if(lo==1) parents.push_back({});
    else{
        ifstream f("d"+to_string(lo-1)+".txt");
        int x;
        while(f>>x){B b={x};for(int i=1;i<lo-1;i++){f>>x;b.push_back(x);} parents.push_back(b);}
        assert(!parents.empty());
    }
    for(int d=lo;d<=hi;d++){
        auto start=chrono::steady_clock::now();
        vector<Code> reps; unordered_map<uint64_t,vector<int>> buckets;
        int n=p3[d-1]; long long tried=0,pass=0;
        for(const auto& rows:parents){
            vector<int> rhs(n);
            for(int x=1;x<n;x++){
                int j=0;while(!dig[x][j])j++;
                rhs[x]=addt[rows[j]][rhs[x-p3[j]]];
            }
            int prev[7];
            for(int j=0;j<7;j++){
                prev[j]=-1;
                for(int l=0;l<j;l++){
                    bool same=true;
                    for(int row:rows)if(dig[row][l]!=dig[row][j]){same=false;break;}
                    if(same)prev[j]=l;
                }
            }
            vector<int> order(n);for(int i=0;i<n;i++)order[i]=i;
            stable_sort(order.begin(),order.end(),[](int a,int b){return wt[a]>wt[b];});
            for(int v=0;v<2187;v++){
                bool ok=true;
                for(int j=0;j<7;j++)if(prev[j]>=0 && dig[v][j]<dig[v][prev[j]]){ok=false;break;}
                if(!ok)continue;
                tried++;
                for(int x:order){
                    int a=wt[x]+1+wt[addt[rhs[x]][v]];
                    int b=wt[x]+2+wt[addt[rhs[x]][negv[v]]];
                    if(a==14 || a==15 || b==14 || b==15){ok=false;break;}
                }
                if(!ok)continue;
                pass++;
                uint64_t sig=0;
                for(int i=0;i<3;i++)for(int x=0;x<n;x++){
                    int z=addt[rhs[x]][i==0?0:i==1?v:negv[v]];
                    int a=one[x]+(i==1)+one[z], b=two[x]+(i==2)+two[z];
                    sig+=mix64(32*a+b);
                }
                B nr=rows;nr.push_back(v);
                Obj o=object(nr);
                auto& bucket=buckets[sig];bool known=false;
                int images[729]; images[0]=0;
                for(int idx:bucket){
                    const auto& t=reps[idx].templ;
                    if(t[0]==o.cnt[0] && equiv(t,o,d,0,images)){known=true;break;}
                }
                if(!known){
                    bucket.push_back(reps.size());
                    reps.push_back({nr,gettempl(o,d)});
                }
            }
        }
        ofstream f("d"+to_string(d)+".txt");
        parents.clear();
        for(const auto& c:reps){
            parents.push_back(c.rows);
            for(int row:c.rows)f<<row<<" ";
            f<<"\n";
        }
        cerr<<"d="<<d<<" extensions="<<tried<<" pass="<<pass
            <<" classes="<<reps.size()<<" sec="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        int expected[]={1,21,374,3705,4413,637,22};
        assert((int)reps.size()==expected[d]);
    }
}
'''
(work / "catalog.cpp").write_text(src)
if compiler:
    subprocess.run([compiler, "-O3", "-std=c++17", "catalog.cpp", "-o", "catalog"],
                   cwd=work, check=True)
    subprocess.run(["./catalog", "1", "4"], cwd=work, check=True, timeout=260)
else:
    print("Need a NumPy catalog implementation.")
```
