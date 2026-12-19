```python
import os, shutil, subprocess, tempfile
from pathlib import Path
from time import monotonic

# Keep one file per completed four-vertex graph, so later runs can test orders
# without repeating profile generation. Each line is A's nine masks, then D's.
work = Path(tempfile.mkdtemp(prefix="nonet22_"))
print("profile directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using Row=array<int,16>;
int nb[4], e, U, cap[4], k[16], sa, xa[4], ha[16], cost[16], wd[9], wa[9];
int am[16], needT[6], nneed;
Row A{}, D{};
vector<int> M, opts;
vector<Row> act;
long long reps, ans[100];
FILE *out;
int pc(int x){return __builtin_popcount((unsigned)x);}
bool earlier(const Row& x,const Row& y,const Row& p){
    for(int m:M) if(x[p[m]]!=y[m]) return x[p[m]]<y[m];
    return false;
}
bool equalp(const Row& x,const Row& y,const Row& p){
    for(int m:M) if(x[p[m]]!=y[m]) return false;
    return true;
}
bool independent(int h,int left,int n,const int *d,const int *eligible,int sz){
    if(n+pc(left)>=10) return true;
    for(int i=h;i<sz;++i)
        if(independent(i+1,left&am[d[i]],n+eligible[i],d,eligible,sz)) return true;
    return false;
}
void finish(int sd,int loss,int supp){
    if(sd<sa) return;
    for(int u:M){
        int n=0;
        for(int m:M) if(m&u) n+=D[m];
        if(n<k[u]) return;
    }
    for(int m:M) if(A[m]) for(int t=0;t<4;t++)
        if(!(m>>t&1) && !(nb[t]&m)){
            bool ok=false;
            for(int d:M) if((supp>>d&1)&&!(d&m)&&(d>>t&1)){ok=true;break;}
            if(!ok) return;
        }
    for(int i=0;i<nneed;i++){
        bool ok=false;
        for(int m:M) if((A[m]||D[m]) && (m&needT[i])==needT[i]){ok=true;break;}
        if(!ok)return;
    }
    for(auto &p:act){
        if(equalp(A,A,p) && earlier(D,D,p)) return;
        if(sd==sa && (earlier(D,A,p) || (equalp(D,A,p)&&earlier(A,D,p)))) return;
    }
    for(int u:M){
        int d[16],eligible[16],sz=0;
        for(int m:M) if(D[m] && !(u&m)){d[sz]=m;eligible[sz++]=D[m];}
        if(independent(0,511^am[u],k[u],d,eligible,sz))return;
    }
    int edges=81+e+sa-loss;
    ++ans[edges];
    for(int v:wa)fprintf(out,"%x",v);
    fputc(' ',out);
    for(int v:wd)fprintf(out,"%x",v);
    fprintf(out," %d\n",edges);
}
void drec(int i,int lo,int sd,int loss,int supp,int *xc){
    if(i==9){finish(sd,loss,supp);return;}
    if(sd+4*(9-i)<sa) return;
    for(int j=lo;j<(int)opts.size();++j){
        int m=opts[j],c=loss+cost[m];
        if(c>sa+e-10)continue;
        bool ok=true;
        for(int t=0;t<4;t++) if((m>>t&1)&&xc[t]>=cap[t])ok=false;
        if(!ok)continue;
        for(int t=0;t<4;t++)xc[t]+=(m>>t)&1;
        wd[i]=m; ++D[m];
        drec(i+1,j,sd+k[m],c,supp|(1<<m),xc);
        --D[m];
        for(int t=0;t<4;t++)xc[t]-=(m>>t)&1;
    }
}
void side(int s){
    sa=s;
    for(auto &p:act)if(earlier(A,A,p))return;
    for(int t=0;t<4;t++)xa[t]=0;
    for(int m:M){
        int z=0;
        for(int i=0;i<9;i++)if(wa[i]&m)z|=1<<i;
        am[m]=z;ha[m]=pc(z);cost[m]=ha[m]-k[m];
        if(cost[m]<0)return;
        if(m && !(m&(m-1)))xa[__builtin_ctz(m)]=ha[m];
    }
    for(int t=0;t<4;t++)if(xa[t]+1>cap[t])return;
    ++reps;
    opts.clear();
    for(int d:M){
        if(cost[d]>sa+e-10)continue;
        bool ok=true;
        for(int t=0;t<4;t++)if(!(d>>t&1)&&!(nb[t]&d)){
            bool wit=false;
            for(int a:M)if(A[a]&&!(a&d)&&(a>>t&1)){wit=true;break;}
            if(!wit)ok=false;
        }
        if(ok)opts.push_back(d);
    }
    if(opts.empty()||opts[0]!=0)return;
    int xc[4];copy(xa,xa+4,xc);
    wd[0]=0;D[0]=1;
    drec(1,0,0,0,1,xc);
    D[0]=0;
}
void arec(int i,int lo,int s){
    if(s>18-e || s+4*(9-i)<10-e)return;
    if(i==9){side(s);return;}
    for(int j=lo;j<(int)M.size();j++){
        int m=M[j];wa[i]=m;++A[m];
        arec(i+1,j,s+k[m]);--A[m];
    }
}
int main(int argc,char**argv){
    U=atoi(argv[1]);out=fopen(argv[2],"w");if(!out)return 1;
    int z=0; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,z++)
        if(U>>z&1){nb[i]|=1<<j;nb[j]|=1<<i;e++;}
    for(int i=0;i<4;i++){
        cap[i]=9-pc(nb[i]);
        for(int j=i+1;j<4;j++)if(!(nb[i]>>j&1)&&!(nb[i]&nb[j]))
            needT[nneed++]=(1<<i)|(1<<j);
    }
    for(int m=0;m<16;m++){
        k[m]=pc(m);bool ok=true;
        for(int i=0;i<4;i++)if((m>>i&1)&&(nb[i]&m))ok=false;
        if(ok)M.push_back(m);
    }
    array<int,4> p={0,1,2,3};
    do{
        Row q{};for(int m=0;m<16;m++)for(int i=0;i<4;i++)
            if(m>>i&1)q[m]|=1<<p[i];
        bool ok=true;
        for(int i=0;i<4;i++)if(q[nb[i]]!=nb[p[i]])ok=false;
        if(ok)act.push_back(q);
    }while(next_permutation(p.begin(),p.end()));
    wa[0]=0;A[0]=1;arec(1,0,0);
    printf("side reps %lld; profiles by E:",reps);
    for(int i=91;i<100;i++)if(ans[i])printf(" %d:%lld",i,ans[i]);
    puts("");return fclose(out)!=0;
}
'''
cc = next((p for x in ("c++","g++","clang++") if (p:=shutil.which(x))), None)
if cc is None:
    print("No C++ compiler; use NumPy enumeration in the next run.")
else:
    exe = str(work / "enum")
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    # Bit order on T: 01,02,03,12,13,23.
    from itertools import combinations
    E=list(combinations(range(4),2))
    ts={"C4":[(0,1),(1,2),(2,3),(0,3)],"P4":[(0,1),(1,2),(2,3)],
        "star":[(0,1),(0,2),(0,3)],"matching":[(0,1),(2,3)],
        "P3_iso":[(0,1),(1,2)],"edge":[(0,1)],"empty":[]}
    deadline=monotonic()+275
    for name,T in ts.items():
        t=monotonic()
        if t>=deadline: break
        fn=work/(name+".txt")
        try:
            r=subprocess.run([exe,str(sum(1<<E.index(ij) for ij in T)),str(fn)],
                             capture_output=True,text=True,check=True,timeout=deadline-t)
        except subprocess.TimeoutExpired:
            print(name,"incomplete",flush=True)
            break
        print(name,r.stdout.strip(),"seconds",round(monotonic()-t,2),flush=True)
```
