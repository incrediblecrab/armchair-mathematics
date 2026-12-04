```python
import json, pathlib, subprocess, tempfile
from collections import Counter

work = pathlib.Path(tempfile.mkdtemp(prefix="sixfiber_", dir="."))
print("Workspace:", work, flush=True)
jobs = json.loads(pathlib.Path("packet9_jobs.json").read_text())
(work/"jobs.json").write_text(json.dumps(jobs))
(work/"lift.cpp").write_text(r'''
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
using namespace std;
using Col=array<int,6>;
using Mat=array<Col,3>;
using Cap=array<int,9>;
using U=uint64_t;
U bad[64][64][7];

template<class Emit>
void lift(const Mat &b,int q,const Cap &cap,Emit emit) {
    // At a fixed free count x, the six basis counts are B*x mod 2q.
    // The correction from lifting B depends only on the three parities of x.
    U forbid[8]={};
    for(int x=0;x<=cap[6];++x) for(int y=0;y<=cap[7];++y)
    for(int z=0;z<=cap[8];++z) {
        int base=x+y+z, high=0, eligible=0;
        bool possible=true;
        for(int i=0;i<6;++i) {
            int a=b[0][i]*x+b[1][i]*y+b[2][i]*z, lo=a&(q-1);
            if(lo>cap[i]) {possible=false;break;}
            base+=lo;
            if(a&q) high |= 1<<i;
            if(lo+q<=cap[i]) eligible |= 1<<i;
        }
        if(!possible) continue;
        int v=(x&1)+2*(y&1)+4*(z&1);
        for(int t : {2*q,10*q}) {
            int diff=t-base;
            if(diff>=0 && diff<=6*q && diff%q==0)
                forbid[v] |= bad[high][eligible][diff/q];
        }
        if(forbid[0]&1) return;
    }
    int choices[3][32],n[3]={};
    for(int k=0;k<3;++k) {
        int sum=1;
        for(int a:b[k]) sum+=a;
        assert(sum%q==0);
        for(int d=0;d<64;++d)
            if(__builtin_parity(unsigned(d))==((sum/q)&1)
               && !(forbid[1<<k]>>d&1))
                choices[k][n[k]++]=d;
    }
    for(int i=0;i<n[0];++i) for(int j=0;j<n[1];++j) {
        int a=choices[0][i],c=choices[1][j];
        if(forbid[3]>>(a^c)&1) continue;
        for(int k=0;k<n[2];++k) {
            int d=choices[2][k];
            if((forbid[5]>>(a^d)&1) || (forbid[6]>>(c^d)&1)
               || (forbid[7]>>(a^c^d)&1)) continue;
            Mat m=b;
            int bits[3]={a,c,d};
            for(int s=0;s<3;++s) for(int r=0;r<6;++r)
                m[s][r]+=q*((bits[s]>>r)&1);
            emit(m);
        }
    }
}

int main(int argc,char **argv) {
    FILE *out=fopen(argv[1],"w"); assert(out);
    for(int h=0;h<64;++h) for(int e=0;e<64;++e) for(int d=0;d<64;++d)
        if(!((h^d)&~e))
            bad[h][e][__builtin_popcount(unsigned(h^d))] |= U(1)<<d;
    int job;
    while(scanf("%d",&job)==1) {
        int rows[9]; Cap cap,half;
        for(int &v:rows) scanf("%d",&v);
        for(int i=0;i<9;++i) {scanf("%d",&cap[i]);half[i]=cap[i]/2;}
        Mat b{};
        for(int k=0;k<3;++k) for(int r=0;r<6;++r) b[k][r]=(rows[r]>>k)&1;
        int m4=0,m8=0;
        lift(b,2,half,[&](const Mat &v){
            ++m4;
            lift(v,4,cap,[&](const Mat &w){
                ++m8;
                fprintf(out,"%d",job);
                for(auto &c:w) for(int x:c) fprintf(out," %d",x);
                fputc('\n',out);
            });
        });
        printf("%d %d %d\n",job,m4,m8);
    }
    fclose(out);
}
''')
subprocess.run(["g++","-O3","-std=c++17",str(work/"lift.cpp"),"-o",str(work/"lift")],check=True)
inputs = "".join(" ".join(map(str,[i]+j["row"]+j["cap"]))+"\n" for i,j in enumerate(jobs))
res = subprocess.run([str((work/"lift").resolve()),str(work/"H.txt")],input=inputs,
                     text=True,capture_output=True,check=True,timeout=240)
counts = Counter()
for line in res.stdout.splitlines():
    i,n4,n8 = map(int,line.split())
    key = jobs[i]["two"],jobs[i]["shape"]
    counts[key,4] += n4
    counts[key,8] += n8
for two in (1,0):
    print("loss:", "heavy" if two else "medium",
          "per shape (mod4,mod8):",
          [(counts[(two,s),4],counts[(two,s),8]) for s in range(6)],
          "totals:", [sum(counts[(two,s),q] for s in range(6)) for q in (4,8)])
```
