```python
import os
import shutil
import subprocess
import tempfile
import time
from math import comb, prod

code = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

using V = array<int,5>;
using Mat = array<V,5>;
const int A[5][3]={{0,0,0},{0,1,1},{1,0,1},{1,1,0},{1,1,1}};
const int a[10]={0,0,0,0,1,1,1,2,2,3}, b[10]={1,2,3,4,2,3,4,3,4,4};

template<class Visit>
bool margins(int n, const int u[3], const V& lo, const V& hi, Visit visit) {
    // t is the residue of the count on 110. These are all eight residue vectors.
    for(int t=0;t<8;t++) {
        V v={n-u[2]-t, t+u[2]-u[0], t+u[2]-u[1], t,
             u[0]+u[1]-u[2]-2*t}, extra;
        int left=n, avail=0;
        bool ok=true;
        for(int i=0;i<5;i++) {
            v[i]=lo[i]+((v[i]-lo[i])&7);
            if(v[i]>hi[i]) {ok=false; break;}
            extra[i]=(hi[i]-v[i])/8;
            left-=v[i]; avail+=extra[i];
        }
        if(!ok || left<0 || (left&7) || left/8>avail) continue;
        auto fill=[&](auto&& self,int i,int need,int room)->bool {
            if(i==4) {
                if(need<0 || need>extra[i]) return false;
                v[i]+=8*need;
                bool hit=visit(v);
                v[i]-=8*need;
                return hit;
            }
            int tail=room-extra[i];
            for(int h=max(0,need-tail); h<=min(need,extra[i]);h++) {
                v[i]+=8*h;
                bool hit=self(self,i+1,need-h,tail);
                v[i]-=8*h;
                if(hit) return true;
            }
            return false;
        };
        if(fill(fill,0,left/8,avail)) return true;
    }
    return false;
}

map<V,vector<V>> cacheC;
const vector<V>& columns(const V& m) {
    auto z=cacheC.try_emplace(m);
    auto& out=z.first->second;
    if(z.second) {
        const int u[3]={}; V lo{};
        margins(56,u,lo,m,[&](const V& v){out.push_back(v); return false;});
        auto cost=[&](const V& v){
            int s=0; for(int j=0;j<5;j++) s+=(7*v[j]-4*m[j])*(7*v[j]-4*m[j]);
            return s;
        };
        sort(out.begin(),out.end(),[&](const V& x,const V& y){
            int p=cost(x),q=cost(y); return p!=q ? p<q : x<y;
        });
    }
    return out;
}

Mat flow(const Mat& M,const V& R,const V& D) {
    int w[12][12]={}, total=0;
    for(int i=0;i<5;i++) {
        w[10][i]=R[i]; w[5+i][11]=D[i]; total+=R[i];
        for(int j=0;j<5;j++) w[i][5+j]=M[i][j];
    }
    while(total) {
        int p[12],q[12],s=0,e=1;
        fill(p,p+12,-1); p[10]=10; q[0]=10;
        while(s<e && p[11]<0) {
            int v=q[s++];
            for(int k=0;k<12;k++) if(w[v][k] && p[k]<0) {
                p[k]=v; q[e++]=k;
            }
        }
        assert(p[11]>=0);
        int h=total;
        for(int v=11;v!=10;v=p[v]) h=min(h,w[p[v]][v]);
        for(int v=11;v!=10;v=p[v]) {w[p[v]][v]-=h; w[v][p[v]]+=h;}
        total-=h;
    }
    Mat Y{};
    for(int i=0;i<5;i++) for(int j=0;j<5;j++) Y[i][j]=w[5+j][i];
    return Y;
}

bool solve(int mask,int F,int& tried,Mat& X,array<int,6>& sums) {
    Mat M{}; V m{}; int fsum[3]={};
    for(int i=0;i<5;i++) for(int j=0;j<5;j++) {
        M[i][j]=7*((mask>>(5*i+j))&1); m[j]+=M[i][j];
        if((F>>j)&1) for(int h=0;h<3;h++) fsum[h]+=M[i][j]*A[i][h];
    }
    for(const V& C:columns(m)) {
        ++tried;
        V D{},lo{},hi{}; int n=0,f=0;
        for(int j=0;j<5;j++) {
            bool ref=(F>>j)&1;
            D[j]=ref ? m[j]-C[j] : C[j]; n+=D[j]; if(ref) f+=C[j];
            for(int i=0;i<5;i++) {
                lo[i]+=max(0,D[j]-m[j]+M[i][j]);
                hi[i]+=min(D[j],M[i][j]);
            }
        }
        int u[3]={fsum[0]-f,fsum[1]-f,fsum[2]-f};
        int L[10]={},H[10]={};
        for(int k=0;k<10;k++) for(int j=0;j<5;j++) {
            int cap=M[a[k]][j]+M[b[k]][j];
            L[k]+=max(0,D[j]-m[j]+cap);
            H[k]+=min(D[j],cap);
        }
        // Singleton/pair lower and upper cuts also check complementary
        // four-row/three-row upper cuts, so these exhaust the flow criterion.
        bool hit=margins(n,u,lo,hi,[&](const V& R){
            for(int k=0;k<10;k++) {
                int s=R[a[k]]+R[b[k]]; if(s<L[k] || s>H[k]) return false;
            }
            X=flow(M,R,D); sums={}; int len=0;
            for(int i=0;i<5;i++) for(int j=0;j<5;j++) {
                bool ref=(F>>j)&1;
                if(ref) X[i][j]=M[i][j]-X[i][j];
                int x=X[i][j]; assert(0<=x && x<=M[i][j]); len+=x;
                for(int h=0;h<3;h++) {
                    sums[h]+=x*(ref ? 1-A[i][h] : A[i][h]);
                    sums[h+3]+=x*A[j][h];
                }
            }
            assert(len==56); for(int s:sums) assert(s%8==0);
            return true;
        });
        if(hit) return true;
    }
    return false;
}

int main(int argc,char** argv) {
    int F=atoi(argv[1]);
    vector<int> cp;
    for(int j=1;j<=3;j++) cp.push_back(j);
    vector<V> colperms;
    do {
        V p={0,cp[0],cp[1],cp[2],4}; bool ok=true;
        for(int j=0;j<5;j++) if(((F>>j)^(F>>p[j]))&1) ok=false;
        if(ok) colperms.push_back(p);
    } while(next_permutation(cp.begin(),cp.end()));
    vector<array<int,32>> cmap(colperms.size());
    for(size_t h=0;h<cmap.size();h++) for(int x=0;x<32;x++)
        for(int j=0;j<5;j++) if((x>>j)&1) cmap[h][x]|=1<<colperms[h][j];

    vector<unsigned char> seen(1<<25);
    int reps=0,count=0,first=0,worst=0,wm=0;
    Mat wx{}; array<int,6> ws{};
    for(unsigned mask=(1u<<14)-1;mask<(1u<<25);) {
        if(!seen[mask]) {
            int orbit=0;
            for(const auto& cm:cmap) {
                V rows{}; for(int i=0;i<5;i++) rows[i]=cm[(mask>>(5*i))&31];
                sort(rows.begin()+1,rows.begin()+4);
                do {
                    int z=0; for(int i=0;i<5;i++) z|=rows[i]<<(5*i);
                    if(!seen[z]) {seen[z]=1; ++orbit;}
                } while(next_permutation(rows.begin()+1,rows.begin()+4));
            }
            assert(orbit); ++reps; count+=orbit;
            int tried=0; Mat X{}; array<int,6> sums{};
            if(!solve(mask,F,tried,X,sums)) {
                cout<<"CANDIDATE Fmask="<<F<<" support="<<mask
                    <<" admissible_columns="<<tried<<" reps_so_far="<<reps<<endl;
                return 0;
            }
            if(tried==1) first+=orbit;
            if(tried>worst) {worst=tried; wm=mask; wx=X; ws=sums;}
        }
        unsigned low=mask&-mask, r=mask+low;
        mask=r+(((r^mask)/low)>>2);
    }
    assert(count==4457400);
    cout<<"CLOSED Fmask="<<F<<" labeled="<<count<<" orbits="<<reps
        <<" first_column_sufficient="<<first<<" worst_columns="<<worst<<endl;
    cout<<"W "<<wm; for(auto row:wx) for(int x:row) cout<<" "<<x;
    for(int s:ws) cout<<" "<<s; cout<<endl;
}
"""

cc = next((p for x in ("c++", "g++", "clang++") if (p := shutil.which(x))), None)
if cc is None:
    print("No C++ compiler; use a NumPy support-cover search next.")
else:
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as d:
        src, exe = os.path.join(d, "m.cc"), os.path.join(d, "m")
        with open(src, "w") as f:
            f.write(code)
        subprocess.run([cc, "-O3", "-std=c++17", src, "-o", exe], check=True)
        for F in (18, 14, 9):
            # Zero-based {1,4}, {1,2,3}, and the one-based {1,4} interpretation.
            remaining = 280 - (time.monotonic() - start)
            if remaining < 4:
                break
            try:
                run = subprocess.run([exe, str(F)], text=True, capture_output=True,
                                     check=True, timeout=remaining)
            except subprocess.TimeoutExpired:
                print("TIME LIMIT for Fmask", F, flush=True)
                break
            print(run.stdout, end="", flush=True)
            for line in run.stdout.splitlines():
                if line.startswith("W "):
                    nums = list(map(int, line.split()[1:]))
                    mask, x = nums[0], nums[1:26]
                    M = [7*((mask >> i) & 1) for i in range(25)]
                    print("caps", [M[i:i+5] for i in range(0,25,5)],
                          "X", [x[i:i+5] for i in range(0,25,5)],
                          "sum", nums[26:],
                          "indexed_for_X", prod(comb(m,h) for m,h in zip(M,x)),
                          flush=True)
            if "CANDIDATE" in run.stdout:
                break
```
