```python
from itertools import product
from collections import Counter
import os, subprocess, tempfile

# Independent audit of the residual-cap calculation, including ALL 30
# profiles. For n labeled residual points use their affine relation space
# K <= F3^n. It satisfies 1.K = color.K = 0. Distinctness and the cap
# condition are exactly minimum nonzero Hamming weight >= 4 in K.
# Enumerate each possible K once in RREF, without normalizing a cap basis.
src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int MAX=2187;
short plusv[MAX][MAX],negv[MAX],sp[MAX];
bool inK[MAX],small[MAX];
int pw[9],n,m,D,lab[8],proj[256],p[3],lim[2],rr;
vector<vector<int>> rows;
vector<int> masks[2];
long long tested,passed,byrank[8];

bool fits(int g){
    int representatives[72],nr=0;
    for(int q:masks[g]){
        bool hit=false;
        for(int i=0;i<nr;i++)if(inK[plusv[q][negv[representatives[i]]]]){
            hit=true;break;
        }
        if(!hit){
            if(nr==lim[g])return false;
            representatives[nr++]=q;
        }
    }
    return true;
}
void dfs(int dep,int size){
    if(dep==rr){
        tested++;
        if(fits(0) && fits(1)){passed++;byrank[n-1-rr]++;}
        return;
    }
    for(int v:rows[dep]){
        bool ok=true;
        for(int i=0;i<size;i++){
            int y=plusv[sp[i]][v],z=plusv[sp[i]][negv[v]];
            if(small[y]||small[z]){ok=false;break;}
            sp[i+size]=y; sp[i+2*size]=z;
        }
        if(!ok)continue;
        for(int i=size;i<3*size;i++)inK[sp[i]]=true;
        dfs(dep+1,3*size);
        for(int i=size;i<3*size;i++)inK[sp[i]]=false;
    }
}
void run(){
    int k=0;
    for(int a=0;a<3;a++)for(int j=0;j<p[a];j++)lab[k++]=a;
    int second=-1;
    for(int i=1;i<n;i++)if(lab[i]!=lab[0]){second=i;break;}
    vector<int> freecols;
    for(int i=1;i<n;i++)if(i!=second)freecols.push_back(i);
    D=freecols.size();
    for(int u=0;u<pw[D];u++){
        int s=0,h=0,wt=0;
        for(int j=0;j<D;j++){
            int a=u/pw[j]%3;
            s+=a;h+=a*lab[freecols[j]];wt+=(a!=0);
        }
        int b=0;
        if(second>=0)b=((lab[0]*s-h)*(lab[second]-lab[0])%3+3)%3;
        wt+=(b!=0)+((s+b)%3!=0);
        small[u]=wt<4;
    }
    for(auto &v:masks)v.clear();
    for(int mask=0;mask<(1<<n);mask++){
        int j=__builtin_popcount((unsigned)mask),sum=p[1]+2*p[2];
        for(int i=0;i<n;i++)if(mask>>i&1)sum+=lab[i];
        if(sum%3)continue;
        int g=8-m-j;
        if(g<0||g>1)continue;
        int u=0;
        for(int i=0;i<D;i++)if(mask>>freecols[i]&1)u+=pw[i];
        masks[g].push_back(u);
    }
    tested=passed=0;fill(byrank,byrank+8,0);
    for(int piv=0;piv<(1<<D);piv++){
        rows.clear();
        for(int i=0;i<D;i++)if(piv>>i&1){
            vector<int> row{pw[i]};
            for(int j=i+1;j<D;j++)if(!(piv>>j&1)){
                int a=row.size();
                for(int t=0;t<a;t++){
                    int v=row[t];row.push_back(v+pw[j]);row.push_back(v+2*pw[j]);
                }
            }
            rows.push_back(row);
        }
        rr=rows.size();
        dfs(0,1);
    }
    printf("%d %d %d %d %lld %lld",m,p[0],p[1],p[2],tested,passed);
    for(int d=0;d<8;d++)printf(" %lld",byrank[d]);
    puts("");
}
int main(){
    pw[0]=1;for(int i=1;i<9;i++)pw[i]=3*pw[i-1];
    for(int i=0;i<MAX;i++){
        negv[i]=3*negv[i/3]+(3-i%3)%3;
        for(int j=0;j<MAX;j++)
            plusv[i][j]=3*plusv[i/3][j/3]+(i%3+j%3)%3;
    }
    sp[0]=0;inK[0]=true;
    for(m=4;m<=6;m++){
        n=16-2*m;lim[0]=(m==4?7:m==5?3:1);lim[1]=(m==4?11:m==5?1:0);
        for(p[0]=0;p[0]<=n;p[0]++)for(p[1]=0;p[1]<=n-p[0];p[1]++){
            p[2]=n-p[0]-p[1];run();
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"relations")
    subprocess.run(["c++","-O3","-std=c++17","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    text=subprocess.check_output([exe],text=True,timeout=235)
bad={m:{} for m in (4,5,6)}
stats=Counter()
for line in text.splitlines():
    m,c,a,b,tested,passed,*ranks=map(int,line.split())
    assert passed==sum(ranks)
    stats[m]+=tested
    if passed: bad[m][c,a,b]={r:v for r,v in enumerate(ranks) if v}
for m in bad:
    print("m",m,"profile-kernel pairs examined",stats[m],
          "survivors (residual profile: affine rank -> count)",bad[m],flush=True)

# For each rank function, record the exact reason for pruning: a feasible
# Rado quota whose residual profile cannot accommodate both center bounds.
def minrank(v):
    return next(i for i,cap in enumerate((1,2,4,9,20)) if v<=cap)
profiles=[(c,a,16-c-a) for c in range(17) for a in range(17-c)
          if a>=16-c-a and (2*a+c-16)%3==0]
assert len(profiles)==30
openstates=[]
closed=Counter()
for p in profiles:
    qs=[]
    for q in product(*(range(v//2+1) for v in p)):
        m=sum(q)
        if m not in bad: continue
        rem=tuple(x-2*y for x,y in zip(p,q))
        if rem not in bad[m]:
            qs.append((m,tuple(sum(q[i] for i in range(3) if j>>i&1)
                               for j in range(8))))
    for s in range(4,7):
        for x,y,z in product(*(range(minrank(v),min(s,max(0,v-1))+1) for v in p)):
            for xy,xz,yz in product(range(max(x,y),min(s,x+y)+1),
                                    range(max(x,z),min(s,x+z)+1),
                                    range(max(y,z),min(s,y+z)+1)):
                D=(0,x,y,xy,z,xz,yz,s)
                if any(D[i]+D[j]<D[i|j]+D[i&j] for i in range(8) for j in range(i)):
                    continue
                m=next((m for m,q in qs if all(a<=b for a,b in zip(q,D))),None)
                if m is None: openstates.append((p,D))
                else: closed[s,m]+=1
print("Excluded rank functions by (within-layer span rank, first sufficient quota size):",
      sorted(closed.items()))
print("Surviving rank functions:",openstates)
```
