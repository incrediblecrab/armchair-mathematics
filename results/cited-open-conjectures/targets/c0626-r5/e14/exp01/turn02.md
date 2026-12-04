```python
from pathlib import Path
import subprocess
w = Path("/tmp/tenpair_09r6cw26")
s = r'''
#define main enum_main
#include "enum.cpp"
#undef main
#include <map>
#include <numeric>
#include <sstream>
using Mask=uint32_t;
vector<Mask> layers(const vector<int>& P,int n){
    vector<Mask> A(n),B(n); A[0]=1;
    for(int p:P){
        for(int x=0;x<n;x++)
            B[x]=A[x]|(A[plusv[x][negv[p]]]<<1)|(A[plusv[x][p]]<<2);
        swap(A,B);
    }
    return A;
}
bool disj3(const vector<int>& terms){
    vector<Mask> triples;
    for(int k=2;k<(int)terms.size();k++)
    for(int j=1;j<k;j++)
    for(int i=0;i<j;i++)
        if(plusv[terms[i]][terms[j]]==negv[terms[k]]){
            Mask m=(1u<<i)|(1u<<j)|(1u<<k);
            for(auto t:triples)if(!(t&m))return true;
            triples.push_back(m);
        }
    return false;
}
struct Info{
    int r,n,id; vector<int>P,T,C;
    vector<Mask>A;
    vector<unsigned char> paired;
    bool hyper=true, baseok=true;
    Info(int r_,int i, const vector<int>& B):r(r_),n(pw[r]),id(i),paired(n){
        for(int k=0;k<r;k++)P.push_back(pw[k]);
        for(int b:B){P.push_back(b);if(wt[b]%3!=1)hyper=false;}
        for(int p:P){T.push_back(p);T.push_back(p);paired[p]=1;}
        T.push_back(0);
        if(disj3(T)){baseok=false;return;}
        A=layers(P,n);assert(!(A[0]&(3u<<14)));
        for(int x=1;x<n;x++){
            if(paired[negv[x]] || (A[negv[x]]&(3u<<13)))continue;
            T.push_back(x);bool ok=!disj3(T);T.pop_back();
            if(ok)C.push_back(x);
        }
    }
    bool edge(int a,int b){
        int z=negv[plusv[a][b]];
        return z && !paired[z] && !(A[z]&(3u<<12));
    }
};
vector<vector<int>> load(int r){
    ifstream f("r"+to_string(r)+".txt"); string line;vector<vector<int>> out;
    while(getline(f,line)){
        istringstream is(line);vector<int>B;int b;while(is>>b)B.push_back(b);
        assert((int)B.size()==10-r);out.push_back(B);
    }return out;
}
'''
(w/"info.hpp").write_text(s)
(w/"stats.cpp").write_text(r'''
#include "info.hpp"
int main(){init();
 for(int r=7;r>=4;r--){
    auto bs=load(r);
    int base[2]={},ind[2]={},core[2]={},mx[2]={};
    map<int,int> hist;
    for(int i=0;i<(int)bs.size();i++){
        Info h(r,i,bs[i]);int u=h.hyper;
        if(!h.baseok)continue;
        base[u]++;
        if(u){
            vector<int>P;
            for(int p:h.P)P.push_back(plusv[p][2]/3);
            // Dropping coordinate 0 is injective on the sum-zero direction hyperplane.
            auto a=layers(P,pw[r-1]);Mask full=(1u<<21)-1;
            for(auto m:a)full&=m;
            hist[(full>>6)&1023]++;
        }
        auto c=h.C;if(c.size()<8)continue;ind[u]++;
        bool changed=true;
        while(changed && c.size()>=8){
            vector<int> t;for(int a:c){
                int deg=0;for(int b:c)if(a!=b && h.edge(a,b) && ++deg==7)break;
                if(deg>=7)t.push_back(a);
            }
            changed=t.size()!=c.size();swap(t,c);
        }
        if(c.size()>=8){core[u]++;mx[u]=max(mx[u],(int)c.size());}
    }
    cout<<"r="<<r<<" base / >=8 individuals / 7-core / max-core, full affine then hyperplane: ";
    for(int u:{0,1})cout<<" ["<<base[u]<<","<<ind[u]<<","<<core[u]<<","<<mx[u]<<"]";
    cout<<"\nhyperplane full-layer patterns (6..15):";
    for(auto kv:hist)cout<<" "<<kv.first<<":"<<kv.second;cout<<endl;
 }
}
''')
subprocess.run(["g++","-O3","-std=c++17","stats.cpp","-o","stats"],cwd=w,check=True)
subprocess.run(["./stats"],cwd=w,check=True,timeout=265)
```
