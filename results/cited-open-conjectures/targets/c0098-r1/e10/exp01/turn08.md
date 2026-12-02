```python
from itertools import chain
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, shutil, subprocess, zlib

def budgets(lo, r, room=36):
    if not r:
        yield ()
    else:
        for d in range(lo, room//r+1):
            for tail in budgets(d, r-1, room-d):
                yield (d,)+tail

def records(k, encoded):
    ds = list(chain.from_iterable(budgets(k,r) for r in range(4,36//k+1)))
    stages = zlib.decompress(base64.b85decode(encoded))
    assert len(ds)==len(stages)
    return list(zip(ds,stages))

six = records(6,"c-obY!43c*2tt+j|Nk6mtu7s6Q&4mo@d+u7sSaOmH#_x=S%9hs+t1o#DTfCny7UovJdn1M7#!39ZU")
five = records(5,"c-nPQ3l4=a2-~tz?tf#Ue8iVL;!2@V7hOw4Rab|2eMdQqm;Mdk7dd<HtOhSuIk5Ncjee7Rn0icZYzC&6g@F@^NRtl@BmDaHOl1t`yzh7cqn9$FbesPK2jK@ApH(&Yj2$vncqW>-QU%u|q3r-T@S(A?Gy8EU29*2?)wam15c%5@N__y7_y!C")
jobs = [(6,D) for D,s in six if s>=2] + [(5,D) for D,s in five if s==4]
assert len(jobs)==22+9

# Compute directly at every h <= s+t-1, independently of the suffix-max
# implementation. For a failed budget, minimize the layer sum over all
# population/profile tuples that pass every individual rectangle.
src=r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using Row=array<int,11>;
struct Part{int n; vector<int> u;};
int k,r,E,K[37][37],D[12],M[12],sel[12],other[12][12][11];
int best,win[12];
Row winL;
vector<Part> opt[12];
void gen(int i,int n,int left,int hi,int f,vector<int>& u){
    if(!left){
        int source=0;
        for(int a:u)source+=max(0,a-(r-2));
        if(source<=E)opt[i].push_back({n,u});
        return;
    }
    if(!f)return;
    for(int a=min(hi,left);a*f>=left;--a){
        u.push_back(a);gen(i,n,left-a,a,f-1,u);u.pop_back();
    }
}
void dfs(int i,int left,int w,Row L){
    if(best<=E)return;
    if(i==r){
        if(!left){
            best=accumulate(L.begin(),L.end(),0);
            copy(sel,sel+r,win);winL=L;
        }
        return;
    }
    int start=(i && D[i]==D[i-1])?sel[i-1]:0;
    for(int a=start;a<(int)opt[i].size();++a){
        const auto &U=opt[i][a];
        int n=U.n,rem=left-n,nw=max(w,n+D[i]);
        if(rem<r-i-1 || w+n+D[i]>36+k)continue;
        int room=0;
        for(int j=i+1;j<r;++j)
            room+=min({M[j],36+k-nw-D[j],D[j]==D[i]?n:36});
        if(rem>room)continue;
        Row T=L;bool ok=true;
        for(int j=0;ok && j<i;++j){
            const auto &v=opt[j][sel[j]].u;
            for(int s=0;ok && s<(int)U.u.size();++s)for(int t=0;t<(int)v.size();++t){
                int hmax=s+t+1,raw=K[U.u[s]][v[t]];
                if(hmax*(raw-other[i][j][hmax-1])>E){ok=false;break;}
                for(int h=1;h<=hmax;++h)
                    T[h-1]=max(T[h-1],raw-other[i][j][h-1]);
            }
        }
        if(!ok || accumulate(T.begin(),T.end(),0)>=best)continue;
        sel[i]=a;dfs(i+1,rem,nw,T);
        if(best<=E)return;
    }
}
int main(){
    for(int a=1;a<=36;++a)for(int b=1;b<=36;++b){
        K[a][b]=36;
        for(int q=1;q<=36;++q)if(36%q==0)
            K[a][b]=min(K[a][b],q*((a+q-1)/q+(b+q-1)/q-1));
    }
    while(scanf("%d%d",&k,&r)==2){
        E=36;
        for(int i=0;i<r;++i){if(scanf("%d",D+i)!=1)return 2;E-=D[i];}
        for(int i=0;i<r;++i){
            opt[i].clear();
            int f=min(k,D[i]-k+1);
            M[i]=min(36-k-D[i],E+(r-2)*f);
            if(D[i]==k)M[i]=min(M[i],gcd(k-1,36));
            vector<int> u;
            for(int n=M[i];n>=1;--n)gen(i,n,n,n,f,u);
            for(int j=0;j<i;++j)for(int h=1;h<2*k;++h){
                int c=0;
                for(int t=0;t<r;++t)c+=(t!=i && t!=j && D[t]>=h);
                other[i][j][h-1]=c;
            }
        }
        best=9999;dfs(0,37-k,0,Row{});
        printf("%d",best);
        if(best<9999){
            printf(" layers=");
            for(int a:winL)if(a)printf("%d,",a);
            printf(" U=");
            for(int i=0;i<r;++i){
                printf("(");
                for(int a:opt[i][win[i]].u)printf("%d,",a);
                printf(")");
            }
        }
        puts("");
    }
}
"""
with TemporaryDirectory() as td:
    exe=str(Path(td)/"audit")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   text=True,input=src,check=True)
    inp="".join(f"{k} {len(D)} "+" ".join(map(str,D))+"\n" for k,D in jobs)
    lines=subprocess.check_output([exe],input=inp,text=True,timeout=240).splitlines()
    assert len(lines)==len(jobs)
    from collections import Counter
    counts=Counter()
    for (k,D),line in zip(jobs,lines):
        E=36-sum(D)
        best=int(line.split()[0])
        stage="rectangle" if best==9999 else "sum" if best>E else "pass"
        counts[k,stage]+=1
        if k==6:
            assert (stage=="pass")== (dict(six)[D]==3)
        else:
            assert stage=="sum"
        if stage!="pass":
            print("k",k,"D",D,"Ecap",E,"first failure",stage,
                  "no rectangle-feasible tuple" if best==9999 else "minimum "+line)
    print("counts",sorted(counts.items()))
```
