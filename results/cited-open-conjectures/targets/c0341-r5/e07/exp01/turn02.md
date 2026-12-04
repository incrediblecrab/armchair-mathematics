```python
from pathlib import Path
import subprocess, shutil
work=Path("ninefaces_zu251jmd").resolve()
assert (work/"cores10.bin").stat().st_size==14468*48

src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using u64=uint64_t;
struct Core{
    int U[24],V[24],A[24],B[24],deg[10]{},mult[10][10]{},ord[10],pos[10];
    vector<int> out[10],cuts[24]; vector<int> bounds;
    bool simple=true;
    Core(const unsigned char* o){
        int f[48],nf=0;fill(f,f+48,-1);
        for(int i=0;i<48;i++)if(f[i]<0){
            int d=i; do{f[d]=nf;int p=o[d];d=p-p%3+(p%3+1)%3;}while(i!=d);nf++;
        }
        if(nf!=10)abort();
        int e=0;
        for(int d=0;d<48;d++)if(d<o[d]){
            U[e]=d/3;V[e]=o[d]/3;int a=A[e]=f[d],b=B[e]=f[o[d]];
            if(a==b)abort();
            deg[a]++;deg[b]++;if(++mult[a][b]>1)simple=false;
            mult[b][a]++;e++;
        }
        int seen=0;
        for(int j=0;j<10;j++){
            int best=-1,score=100000;
            for(int i=0;i<10;i++)if(!(seen>>i&1)){
                int edges=0,neigh=0;
                for(int h=0;h<10;h++)if(!(seen>>h&1)){
                    edges+=mult[i][h];neigh+=(mult[i][h]!=0);
                }
                int rank=edges*100+neigh*10-deg[i];
                if(rank<score)score=rank,best=i;
            }
            pos[best]=j;ord[j]=best;seen|=1<<best;
        }
        for(int i=0;i<24;i++){
            if(pos[A[i]]>pos[B[i]])swap(A[i],B[i]);
            out[pos[A[i]]].push_back(i);
        }
        for(int s=0;s<1024;s++){
            int k=__builtin_popcount((unsigned)s);
            if(k!=3 && (k!=5 || !(s&1)))continue;
            // A vertex cover of size floor(k/2) makes the cut test redundant.
            auto redundant=[&](int t){
                for(int m=t;;m=(m-1)&t){
                    if(__builtin_popcount((unsigned)m)==k/2){
                        bool cover=true;
                        for(int i=0;i<24;i++)
                            if(((t^m)>>A[i]&1)&&((t^m)>>B[i]&1)){cover=false;break;}
                        if(cover)return true;
                    }
                    if(!m)break;
                }
                return false;
            };
            if(redundant(s)||(k==5 && redundant(1023^s)))continue;
            int id=bounds.size();bounds.push_back(k==3?9:18);
            for(int i=0;i<24;i++)if((s>>A[i]&1)&&(s>>B[i]&1))cuts[i].push_back(id);
        }
    }
};
struct DegreeDP{
    Core& c;int r[10];unordered_map<u64,u64> memo[10];
    DegreeDP(Core& g,int low):c(g){for(int i=0;i<10;i++)r[i]=9-low*c.deg[i];}
    u64 go(int j){
        if(j==10)return 1;
        u64 key=0;for(int k=j;k<10;k++){
            int v=r[c.ord[k]];if(v<0)return 0;key=key*10+v;
        }
        auto& m=memo[j];auto it=m.find(key);if(it!=m.end())return it->second;
        return m[key]=assign(j,0,r[c.ord[j]]);
    }
    u64 assign(int j,int h,int left){
        auto &o=c.out[j];
        if(h==(int)o.size())return left?0:go(j+1);
        int b=c.B[o[h]],lo=h+1==(int)o.size()?left:0,hi=min(left,r[b]);u64 n=0;
        for(int i=lo;i<=hi;i++){r[b]-=i;n+=assign(j,h+1,left-i);r[b]+=i;}
        return n;
    }
};
int main(int argc,char**argv){
    ifstream in("cores10.bin",ios::binary);unsigned char raw[48];
    ofstream out("degree_counts.tsv");
    u64 sum[2]={},nonempty[2]={},mx[2]={};int maxi[2]={};int id=0;
    while(in.read((char*)raw,48)){
        Core c(raw);DegreeDP p(c,1);u64 n=p.go(0);int s=c.simple;
        nonempty[s]+=(n!=0);sum[s]+=n;if(n>mx[s])mx[s]=n,maxi[s]=id;
        out<<id<<'\t'<<s<<'\t'<<n<<'\t'<<c.bounds.size()<<'\n';
        id++;
    }
    for(int s:{0,1})cout<<"simple_dual="<<s<<" positive degree solutions "
        <<sum[s]<<" nonempty cores "<<nonempty[s]<<" maximum "<<mx[s]<<" at "<<maxi[s]<<endl;
}
'''
(work/"degree.cpp").write_text(src)
p=subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3","degree.cpp","-o","degree"],cwd=work,capture_output=True,text=True)
assert p.returncode==0,p.stderr
subprocess.run([str(work/"degree")],cwd=work,check=True,timeout=240)
```

