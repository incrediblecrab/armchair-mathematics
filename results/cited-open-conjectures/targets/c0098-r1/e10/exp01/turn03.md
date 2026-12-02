```python
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, shutil, subprocess, zlib

# Reconstruct budgets from the inequalities rather than assume the 4,001
# records are available. Stage 1 is the old pair test; stage 2 sums layers.
src = r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

using Row = array<int,11>;
struct Profile { int n, f; Row u; };
int k,r,E,K[37][37],D[12],capn[12],internal[12][12][11];
vector<Profile> allp, opt[12];
int selected[12];

void partitions(int n,int left,int f,int hi,Row &u){
    if(!left){ allp.push_back({n,f,u}); return; }
    if(f==k) return;
    for(int a=min(hi,left);a>=1;--a){
        if(left-a>(k-f-1)*a) break;
        u[f]=a; partitions(n,left-a,f+1,a,u); u[f]=0;
    }
}

bool search(int i,int left,int largest_weight,const Row &L,int mode){
    if(i==r) return left==0;
    // Equal budgets have identical options. Sort their option indices.
    int first=(i && D[i]==D[i-1]) ? selected[i-1] : 0;
    for(int a=first;a<(int)opt[i].size();++a){
        const auto &U=opt[i][a];
        int n=U.n, rem=left-n;
        if(rem<r-i-1 || n+D[i]+largest_weight>36+k) continue;
        int w=max(largest_weight,n+D[i]), room=0;
        for(int j=i+1;j<r;++j){
            int c=min(capn[j],36+k-w-D[j]);
            if(D[j]==D[i]) c=min(c,n);
            if(c<1){room=-1;break;}
            room+=c;
        }
        if(room<rem) continue;
        Row T=L;
        bool good=true;
        for(int j=0;mode && good && j<i;++j){
            const auto &V=opt[j][selected[j]];
            for(int s=0;good && s<U.f;++s) for(int t=0;t<V.f;++t){
                int m=s+t, h=m+1;
                int b=K[U.u[s]][V.u[t]]-(mode==1 ? r-2 : internal[i][j][m]);
                if(h*b>E){good=false;break;}
                if(mode==2) T[m]=max(T[m],b);
            }
        }
        if(!good) continue;
        if(mode==2){
            int z=0;
            for(int m=2*k-2;m>=0;--m){
                if(m<2*k-2) T[m]=max(T[m],T[m+1]);
                z+=T[m];
            }
            if(z>E) continue;
        }
        selected[i]=a;
        if(search(i+1,rem,w,T,mode)) return true;
    }
    return false;
}

bool feasible(int mode){
    int total=0;
    for(int i=0;i<r;++i){
        auto &v=opt[i]; v.clear();
        int f=min(k,D[i]-k+1);
        for(const auto &U:allp){
            if(U.n>capn[i] || U.f>f || (!mode && U.f!=1)) continue;
            // Each other occupied section has a nonempty first level.
            // These are consequences of the respective pair tests, not
            // additional screens: K(u,1)=u and K(u,v)>=u for v>=1.
            int z=0;
            if(mode) for(int s=0;s<U.f;++s){
                int b=max(0,U.u[s]-(r-2));
                if(mode==1) z=max(z,(s+1)*b); else z+=b;
            }
            if(z<=E) v.push_back(U);
        }
        if(v.empty()) return false;
        total+=v.front().n;
    }
    return total>=37-k && search(0,37-k,0,Row{},mode);
}

void evaluate(int slack){
    E=slack;
    int total=0;
    for(int i=0;i<r;++i){
        int f=min(k,D[i]-k+1);
        capn[i]=min(36-k-D[i], E+(r-2)*f);
        if(D[i]==k) {
            int g=1;
            for(int q=1;q<=k-1;++q) if((k-1)%q==0 && 36%q==0) g=q;
            capn[i]=min(capn[i],g);
        }
        total+=capn[i];
        for(int j=0;j<i;++j) for(int m=0;m<2*k-1;++m){
            int c=0;
            for(int l=0;l<r;++l) if(l!=i && l!=j && D[l]>=m+1) ++c;
            internal[i][j][m]=c;
        }
    }
    int stage=0;
    if(total>=37-k && feasible(0)){
        stage=1;
        if(feasible(1)){
            stage=2;
            if(feasible(2)) stage=3;
        }
    }
    printf("%d %d %d",k,r,stage);
    for(int i=0;i<r;++i) printf(" %d",D[i]);
    puts("");
}
void budgets(int i,int lo,int room){
    if(i==r){evaluate(room);return;}
    for(int d=lo;d*(r-i)<=room;++d){
        D[i]=d;budgets(i+1,d,room-d);
    }
}
int main(int argc,char **argv){
    k=atoi(argv[1]);
    for(int a=1;a<=36;++a) for(int b=1;b<=36;++b){
        K[a][b]=36;
        for(int q=1;q<=36;++q) if(36%q==0)
            K[a][b]=min(K[a][b],q*((a+q-1)/q+(b+q-1)/q-1));
    }
    Row u{};
    for(int n=37-k;n>=1;--n) partitions(n,n,0,n,u);
    for(r=4;r*k<=36;++r) budgets(0,k,36);
}
"""
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; use a Python implementation next turn.")
else:
    with TemporaryDirectory() as td:
        exe = str(Path(td)/"layers")
        subprocess.run([compiler,"-std=c++17","-O3","-x","c++","-","-o",exe],
                       input=src,text=True,check=True)
        for k in (6,5,4,3):
            out = subprocess.check_output([exe,str(k)],text=True)
            rows = [tuple(map(int,line.split())) for line in out.splitlines()]
            counts = Counter((x[1],x[2]) for x in rows)
            print("k",k,"r: [all, arithmetic pass, old pair pass, layer pass]")
            for r in sorted({x[1] for x in rows}):
                print(r,[sum(counts[r,s] for s in range(t,4)) for t in range(4)])
            old = [x[3:] for x in rows if x[2]>=2]
            live = [x[3:] for x in rows if x[2]==3]
            print("old -> layers",len(old),"->",len(live))
            if k==6:
                assert len(old)==22 and len(live)==12
                print("k=6 layer survivors",live)
            # Lossless first-failure ledger in increasing (r,D) order.
            # 0=arithmetic, 1=old pair, 2=layer sum, 3=survives.
            ledger=bytes(x[2] for x in rows)
            print("stage ledger zlib/base85:",
                  base64.b85encode(zlib.compress(ledger,9)).decode(),flush=True)
```
