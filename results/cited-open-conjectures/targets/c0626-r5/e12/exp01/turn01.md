```python
import pathlib, shutil, subprocess, tempfile

work = pathlib.Path(tempfile.mkdtemp(prefix="egz12_", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <random>
#include <stdexcept>
#include <vector>
using namespace std;

constexpr int N=2187;
static uint16_t add3[N][N];
static int pw[8], neg3[N], wt[N], tag3[N], dig[N][7];
static uint64_t mixval[256];

struct Rep {
    vector<int> rows, support;
    vector<uint8_t> mult;
};

bool extend_map(int i, int d, const Rep& src, const Rep& dst, int* im) {
    if (i==d) return true;
    const int n=pw[i];
    for (int w:dst.support) {
        if (dst.mult[w]!=src.mult[n] || dst.mult[neg3[w]]!=src.mult[2*n]) continue;
        bool ok=true;
        for(int x=0;x<n && ok;++x) {
            if(im[x]==w) {ok=false; break;}
            int y=add3[im[x]][w], z=add3[im[x]][neg3[w]];
            if(dst.mult[y]!=src.mult[n+x] || dst.mult[z]!=src.mult[2*n+x]) ok=false;
            im[n+x]=y; im[2*n+x]=z;
        }
        if(ok && extend_map(i+1,d,src,dst,im)) return true;
    }
    return false;
}

Rep make_rep(vector<int> rows) {
    int d=rows.size();
    Rep r; r.rows=rows; r.mult.assign(pw[d],0);
    for(int i=0;i<d;++i) ++r.mult[pw[i]];
    for(int j=0;j<7;++j) {
        int col=0;
        for(int i=0;i<d;++i) col+=pw[i]*dig[rows[i]][j];
        ++r.mult[col];
    }
    for(int i=1;i<pw[d];++i) if(r.mult[i]) r.support.push_back(i);
    return r;
}

int main(int argc,char** argv) {
    pw[0]=1; for(int i=1;i<=7;++i) pw[i]=3*pw[i-1];
    for(int i=0;i<N;++i) {
        for(int j=0;j<N;++j)
            add3[i][j]=3*add3[i/3][j/3]+(i%3+j%3)%3;
        neg3[i]=add3[i][i];
        for(int j=0;j<7;++j) {
            int a=dig[i][j]=i/pw[j]%3;
            wt[i]+=a; tag3[i]+=a==1?16:(a==2);
        }
    }
    mt19937_64 rng(458871);
    for(auto& h:mixval) h=rng();
    int start=stoi(argv[1]), stop=stoi(argv[2]);
    vector<Rep> reps;
    if(start==0) reps.push_back(make_rep({}));
    else {
        ifstream f("level"+to_string(start)+".txt");
        if(!f) throw runtime_error("missing level");
        int a;
        while(f>>a) {
            vector<int> b(start); b[0]=a;
            for(int j=1;j<start;++j) if(!(f>>b[j])) throw runtime_error("bad record");
            reps.push_back(make_rep(b));
        }
    }
    for(int d=start;d<stop;++d) {
        vector<Rep> next;
        map<uint64_t,vector<int>> buckets;
        uint64_t tests=0,passed=0;
        for(const auto& par:reps) {
            int tail[N]={}, last[7], sig[7]={};
            for(int i=0;i<d;++i) {
                for(int x=0;x<pw[i];++x) {
                    tail[x+pw[i]]=add3[tail[x]][par.rows[i]];
                    tail[x+2*pw[i]]=add3[tail[x]][neg3[par.rows[i]]];
                }
                for(int j=0;j<7;++j) sig[j]+=pw[i]*dig[par.rows[i]][j];
            }
            for(int j=0;j<7;++j) {
                last[j]=-1;
                for(int k=0;k<j;++k) if(sig[j]==sig[k]) last[j]=k;
            }
            uint64_t h0=0;
            for(int x=0;x<pw[d];++x) h0+=mixval[tag3[x]+tag3[tail[x]]];
            for(int v=0;v<N;++v) {
                bool ok=true;
                for(int j=0;j<7;++j)
                    if(last[j]>=0 && dig[v][last[j]]>dig[v][j]) {ok=false;break;}
                if(!ok) continue;
                ++tests;
                uint64_t h=h0;
                for(int x=0;x<pw[d];++x) {
                    int y=add3[tail[x]][v];
                    int p=wt[x]+1+wt[y], m=wt[neg3[x]]+2+wt[neg3[y]];
                    if(p==14||p==15||m==14||m==15) {ok=false;break;}
                    h+=mixval[tag3[x]+16+tag3[y]]+mixval[tag3[neg3[x]]+1+tag3[neg3[y]]];
                }
                if(!ok) continue;
                ++passed;
                auto rows=par.rows; rows.push_back(v);
                Rep r=make_rep(rows);
                auto& bucket=buckets[h];
                bool known=false;
                for(int idx:bucket) {
                    const Rep& b=next[idx];
                    if(r.mult[0]!=b.mult[0] || r.support.size()!=b.support.size()) continue;
                    int im[N]; im[0]=0;
                    if(extend_map(0,d+1,r,b,im)) { known=true;break; }
                }
                if(!known) {
                    bucket.push_back(next.size());
                    next.push_back(std::move(r));
                }
            }
        }
        ofstream f("level"+to_string(d+1)+".txt");
        for(const auto& r:next) {
            for(int v:r.rows) f<<v<<' ';
            f<<'\n';
        }
        f.close();
        cout<<"length="<<8+d<<" kernel_dim="<<d+1<<" tested="<<tests
            <<" passed="<<passed<<" inequivalent="<<next.size()<<endl;
        reps.swap(next);
    }
}
"""
(work / "kernels.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    subprocess.run([cc, "-O3", "-std=c++17", "kernels.cpp", "-o", "kernels"],
                   cwd=work, check=True)
    try:
        p = subprocess.run(["./kernels", "0", "7"], cwd=work, capture_output=True,
                           text=True, timeout=225)
        print(p.stdout, p.stderr, "exit", p.returncode)
    except subprocess.TimeoutExpired as e:
        print("Saved completed levels before timeout:", e.stdout)
else:
    print("No C++ compiler; use Python enumeration.")
```
