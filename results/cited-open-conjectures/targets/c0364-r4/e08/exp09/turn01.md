```python
import itertools
import pathlib
import shutil
import subprocess
import tempfile
import numpy as np

work = pathlib.Path(tempfile.mkdtemp(prefix="ktt_join8_", dir=".")).resolve()
print("WORK", work, flush=True)
parts = [tuple(reversed(p)) + (0,) for p in itertools.combinations_with_replacement(range(5), 7)]
assert len(parts) == 330
(work / "parts").write_text("".join(" ".join(map(str, p)) + "\n" for p in parts))

(work / "lr.hpp").write_text(r'''
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using P = std::array<int,8>;
using H = std::array<int,45>;
inline int ix(int i,int j){return j*(j+1)/2+i;}
inline P add(P a,const P& b){for(int i=0;i<8;i++)a[i]+=b[i];return a;}
inline int sizep(const P& a){int s=0;for(int x:a)s+=x;return s;}

// a[r][k] counts letters <= k in skew row r; used[r][k] counts
// occurrences of letter k through row r. Rows are filled in sorted order.
struct LR {
    P l,m,n;
    int a[9][9]{},used[9][9]{},cap[9][9]{},suf[9][10]{},len[9]{};
    int count,limit,keep;
    std::vector<H> sol;
    void row(int r){
        if(r==9){
            ++count;
            if((int)sol.size()<keep){
                H h{};
                for(int j=1;j<=8;j++)for(int i=0;i<=j;i++)
                    h[ix(i,j)]=h[ix(std::min(i,j-1),j-1)]+l[j-1]+a[j][i];
                sol.push_back(h);
            }
            return;
        }
        suf[r][r+1]=0;
        for(int k=r;k>=1;k--){
            int u=m[k-1]-used[r-1][k];
            if(k>1)u=std::min(u,used[r-1][k-1]-used[r-1][k]);
            cap[r][k]=u;
            suf[r][k]=u+suf[r][k+1];
        }
        if(suf[r][1]>=len[r]) letter(r,1,0);
    }
    void letter(int r,int k,int prev){
        if(k>r){
            for(int t=1;t<=r;t++)used[r][t]=used[r-1][t]+a[r][t]-a[r][t-1];
            row(r+1);
            return;
        }
        int lo=std::max(prev,len[r]-suf[r][k+1]);
        int hi=std::min(len[r],prev+cap[r][k]);
        if(r>1)hi=std::min(hi,l[r-2]-l[r-1]+a[r-1][k-1]);
        for(int v=lo;v<=hi && count<limit;v++){
            a[r][k]=v;
            letter(r,k+1,v);
        }
    }
    int run(P L,P M,P N,int lim,int save){
        l=L;m=M;n=N;limit=lim;keep=save;count=0;sol.clear();
        if(sizep(l)+sizep(m)!=sizep(n))return 0;
        for(int i=0;i<8;i++){
            len[i+1]=n[i]-l[i];
            if(len[i+1]<0 || len[i+1]>m[0] || n[i]<m[i] || n[i]-m[i]>l[0])
                return 0;
        }
        row(1);return count;
    }
};
using Mask=std::array<unsigned char,11>;
inline std::array<std::array<int,4>,84> rhombi(){
    std::array<std::array<int,4>,84> d{};int t=0;
    for(int j=2;j<=8;j++)for(int i=1;i<j;i++)
        d[t++]={ix(i,j),ix(i-1,j-1),ix(i-1,j),ix(i,j-1)};
    for(int j=1;j<=7;j++)for(int i=1;i<=j;i++)
        d[t++]={ix(i-1,j),ix(i,j),ix(i-1,j-1),ix(i,j+1)};
    for(int j=1;j<=7;j++)for(int i=1;i<=j;i++)
        d[t++]={ix(i,j),ix(i,j+1),ix(i-1,j),ix(i+1,j+1)};
    assert(t==84);return d;
}
inline int slack(const H& h,const std::array<int,4>& v){
    return h[v[0]]+h[v[1]]-h[v[2]]-h[v[3]];
}
''')

(work / "catalog.cpp").write_text(r'''
#include "lr.hpp"
#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
int main(int argc,char** argv){
    int begin=argc>1?std::atoi(argv[1]):0;
    int end=argc>2?std::atoi(argv[2]):330;
    auto start=std::chrono::steady_clock::now();
    std::ifstream in("parts");std::vector<P> p(330);
    std::vector<int> s(330);
    for(int i=0;i<330;i++){for(int& x:p[i])in>>x;s[i]=sizep(p[i]);}
    assert(in);std::ofstream out("cat."+std::to_string(begin),std::ios::binary);
    LR e;P z={2,1},v={3,2,1};
    assert(e.run(z,z,v,4,2)==2);
    assert(e.run(add(z,z),add(z,z),add(v,v),5,0)==3);
    P t={2,2,1,1},w={3,3,2,2,1,1};
    assert(e.run(t,t,w,8,0)==3 && e.run(add(t,t),add(t,t),add(w,w),8,0)==6);
    auto D=rhombi();
    long long compat=0,twos=0;int b=begin;
    for(;b<end;b++){
        for(int j=0;j<330;j++)for(int k=0;k<330;k++){
            int delta=s[b]+s[j]-s[k];
            if(delta%8)continue;
            compat++;
            int det=delta/8;
            if(det<0 || det>std::min(p[b][0],p[j][0]))continue;
            P n=p[k];for(int& x:n)x+=det;
            if(e.run(p[b],p[j],n,3,2)!=2)continue;
            H x=e.sol[0],y=e.sol[1];if(y<x)std::swap(x,y);
            assert(x!=y);
            std::uint16_t ids[3]={(std::uint16_t)b,(std::uint16_t)j,(std::uint16_t)k};
            out.write((char*)ids,6);
            for(const H* h:{&x,&y})for(int r=2;r<=7;r++)for(int i=1;i<r;i++)
                out.put((char)(*h)[ix(i,r)]);
            Mask mask{};
            for(int q=0;q<84;q++){
                int a=slack(x,D[q]),c=slack(y,D[q]);assert(a>=0 && c>=0);
                if(a+c==0)mask[q/8]|=1u<<(q%8);
            }
            out.write((char*)mask.data(),11);twos++;
        }
        if(std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()>195){
            b++;break;
        }
    }
    out.close();assert(out);
    std::cout<<"lambda ID range ["<<begin<<","<<b<<"), determinant-compatible "
             <<compat<<", coefficient-two "<<twos<<"\n";
}
''')

cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "C++ compiler unavailable"
subprocess.run([cc, "-O3", "-std=c++17", "catalog.cpp", "-o", "catalog"], cwd=work, check=True)
subprocess.run([str(work / "catalog")], cwd=work, check=True)
dt = np.dtype([("ids","=u2",3),("x","u1",21),("y","u1",21),("tight","u1",11)])
cat = np.fromfile(work/"cat.0", dtype=dt)
u = cat["y"].astype(np.int8) - cat["x"].astype(np.int8)
assert np.all(np.gcd.reduce(np.abs(u), axis=1) == 1)
def frequencies(a):
    a = np.ascontiguousarray(a).view(np.dtype((np.void, a.shape[1]))).ravel()
    return np.unique(a, return_counts=True)[1]
c = frequencies(u)
ct = frequencies(np.column_stack((u.view(np.uint8), cat["tight"])))
print("oriented displacement groups", len(c), "largest group", int(max(c)),
      "distinct-boundary matched pairs", int(c @ (c-1)//2))
print("distinct (displacement, midpoint tight mask)", len(ct),
      "largest mask class", int(max(ct)))
print("maximum absolute displacement coordinate", int(np.abs(u).max()))
```
