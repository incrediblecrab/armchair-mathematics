```python
import os, shutil, subprocess, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="cube9_"))
print("work", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <unordered_map>
#include <vector>
using namespace std;

// A half-cube signature records (selected length, projected residue).
// Opposite signatures combine to give a projected witness and a valid lift.
int main() {
    constexpr int N4=6561, N7=4782969, ALL=(1<<21)-1;
    struct Info { int n, a, b, c; };
    Info lo[N4], hi[729];
    for(int k=0;k<N4;k++){
        int n=0,a=0,b=0,c=0,t=k;
        for(int v=0;v<4;v++,t/=9){
            int d=t%9; n+=d; if(v&1)a+=d; if(v&2)b+=d;
        }
        lo[k]={n,a,b,c};
    }
    for(int k=0;k<729;k++){
        int n=0,a=0,b=0,c=0,t=k;
        for(int v=4;v<7;v++,t/=9){
            int d=t%9; n+=d; if(v&1)a+=d; if(v&2)b+=d; c+=d;
        }
        hi[k]={n,a,b,c};
    }
    int rid[9][9][9];
    for(auto &a:rid)for(auto &b:a)for(int &c:b)c=-1;
    rid[0][0][0]=0;
    for(int j=0;j<3;j++)for(int s=1;s<=2;s++){
        int v[3]={}; v[j]=3*s; rid[v[0]][v[1]][v[2]]=1+2*j+s-1;
    }
    vector<uint32_t> prev(N7),cur(N7);
    unordered_map<uint32_t,int> hist[65];
    uint64_t all[65]={}, direct[65]={};
    for(int d7=0;d7<=8;d7++){
        for(int j=0;j<729;j++)for(int i=0;i<N4;i++){
            int n=lo[i].n+hi[j].n+d7;
            uint32_t m=0;
            if(n && n<=36 && n%9==0){
                int r=rid[(lo[i].a+hi[j].a+d7)%9]
                         [(lo[i].b+hi[j].b+d7)%9][(hi[j].c+d7)%9];
                if(n==36){ if(r==0)m=1u<<21; }
                else if(r>=0)m=1u<<(7*(n/9-1)+r);
            }
            cur[j*N4+i]=m;
        }
        // Orthant closure: a recorded indexed choice at y exists at every d>=y.
        for(int stride=1;stride<N7;stride*=9)
            for(int start=0;start<N7;start+=9*stride)
                for(int k=start+stride;k<start+9*stride;k++)
                    cur[k]|=cur[k-stride];
        for(int j=0;j<729;j++)for(int i=0;i<N4;i++){
            int k=j*N4+i,n=lo[i].n+hi[j].n+d7;
            cur[k]|=prev[k];
            ++all[n];
            if(cur[k]&(1u<<21))++direct[n];
            else ++hist[n][cur[k]];
        }
        cur.swap(prev);
    }
    uint64_t checksum=0; for(auto z:all)checksum+=z;
    printf("half profiles %llu (expected 43046721)\n",(unsigned long long)checksum);
    auto neg7=[](int m){return (m&1)|((m&42)<<1)|((m&84)>>1);};
    auto forbidden=[&](uint32_t m){
        return (neg7(m&127)<<14)|(neg7((m>>7)&127)<<7)|neg7(m>>14);
    };
    uint64_t family=0, residual=0;
    for(int a=4;a<=34;a++){
        int b=68-a;
        uint64_t rem=0;
        if(uint64_t(hist[a].size())*hist[b].size()<5000000){
            for(auto [m,c]:hist[a])for(auto [n,d]:hist[b])
                if(!(forbidden(m)&n))rem+=uint64_t(c)*d;
        }else{
            vector<int> cnt(1<<21);
            for(auto [n,d]:hist[b])cnt[n]=d;
            for(int s=1;s<=ALL;s*=2)
                for(int p=0;p<=ALL;p+=2*s)
                    for(int i=p+s;i<p+2*s;i++)cnt[i]+=cnt[i-s];
            for(auto [m,c]:hist[a])rem+=uint64_t(c)*cnt[ALL^forbidden(m)];
        }
        family+=(a==b?1:2)*all[a]*all[b];
        residual+=(a==b?1:2)*rem;
        if(rem)printf("split %d+%d: signatures %zu,%zu; remaining %llu / %llu\n",
            a,b,hist[a].size(),hist[b].size(),(unsigned long long)rem,
            (unsigned long long)(all[a]*all[b]));
    }
    printf("labeled capacities %llu, not excluded by seven-residue cuts %llu\n",
           (unsigned long long)family,(unsigned long long)residual);
}
'''
(work/"s.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    subprocess.run([cc, "-O3", "-std=c++17", str(work/"s.cpp"), "-o", str(work/"s")], check=True)
    subprocess.run([str(work/"s")], check=True, timeout=270)
else:
    print("No C++ compiler; use NumPy orthant closure.")
```
