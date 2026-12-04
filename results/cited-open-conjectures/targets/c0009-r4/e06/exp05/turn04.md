```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import subprocess, shutil, time

work = Path("/tmp/nonet22_phbckdi1")
assert (work/"empty.txt").is_file(), "Enumeration files did not persist"
ts = {"C4":[(0,1),(1,2),(2,3),(0,3)],"P4":[(0,1),(1,2),(2,3)],
      "star":[(0,1),(0,2),(0,3)],"matching":[(0,1),(2,3)],
      "P3_iso":[(0,1),(1,2)],"edge":[(0,1)],"empty":[]}

def canonical(B):
    twin = {}
    for i,b in enumerate(B):
        twin.setdefault(b,[]).append(i)
    C = list(twin.values())
    w = [len(c) for c in C]
    g = [sum(1<<j for j,c in enumerate(C) if B[d[0]]>>c[0]&1) for d in C]
    def label(P):
        while True:
            Q=[]
            for cell in P:
                split={}
                for x in cell:
                    key=tuple(sum((g[x]>>v)&1 for v in group) for group in P)
                    split.setdefault(key,[]).append(x)
                Q.extend(split[k] for k in sorted(split))
            if len(Q)==len(P): break
            P=Q
        if all(len(c)==1 for c in P):
            q=[c[0] for c in P]
            return tuple((w[i],sum(1<<j for j,v in enumerate(q) if g[i]>>v&1)) for i in q)
        h=min((len(c),i) for i,c in enumerate(P) if len(c)>1)[1]
        return min(label(P[:h]+[[x],[v for v in P[h] if v!=x]]+P[h+1:]) for x in P[h])
    return label([[i for i in range(len(C)) if w[i]==s] for s in sorted(set(w))])

graphs={}
orig=Counter()
for name,T in ts.items():
    for line in (work/(name+".txt")).read_text().splitlines():
        a,d,e=line.split()
        masks=[int(c,16) for c in a+d]
        B=[0]*22
        for i,j in combinations(range(22),2):
            blue=((i-18,j-18) in T if i>=18 else
                  bool(masks[i]&(1<<(j-18))) if j>=18 else
                  i<9<=j and not (masks[i]&masks[j]))
            if blue:
                B[i]|=1<<j; B[j]|=1<<i
        assert sum(b.bit_count() for b in B)==2*int(e)
        key=canonical(B)
        orig[name]+=1
        graphs.setdefault(key,(name,a,d,int(e),B))
reps=list(graphs.values())
print("profiles",orig,"distinct blue graphs",len(reps),
      "edges",sorted(Counter(x[3] for x in reps).items()),
      "twin classes",sorted(Counter(len(k) for k in graphs).items()),flush=True)
(work/"orders.in").write_text("".join(f"{h} "+" ".join(map(str,B))+"\n" for h,(_,_,_,_,B) in enumerate(reps)))
(work/"keys.txt").write_text("".join(f"{n} {a} {d} {e}\n" for n,a,d,e,_ in reps))

src=r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
using namespace std;
constexpr int N=22, ALL=(1<<N)-1;
int B[N],red[N],tw[N],l[N],r[N],lm[N+1],rm[N+1],L[N+1][N+1],R[N+1][N+1],word[N];
signed char alpha[1<<N];
int ac(int s){
    if(alpha[s]>=0)return alpha[s];
    int i=__builtin_ctz((unsigned)s),t=s&(s-1);
    return alpha[s]=max(ac(t),1+ac(t&red[i]));
}
bool cell(int i,int j){
    int u=l[i],v=r[j],dl=0,dr=0;
    if((red[u]>>v)&1){
        dl=1+max(1,R[i][j]);
        dr=1+max(1,L[i][j]);
        int mid=ALL^(lm[i+1]|rm[j+1]);
        if(dl+ac(mid&red[u])>=10 || dr+ac(mid&red[v])>=10)return false;
    }
    L[i][j+1]=max(L[i][j],dl);
    R[i+1][j]=max(R[i][j],dr);
    return true;
}
bool complete(int a,int b){
    for(int i=0;i<a;i++)word[i]=l[i];
    for(int j=0;j<b;j++)word[N-1-j]=r[j];
    int hi[N]={},lo[N]={};
    for(int gap=1;gap<N;gap++){
        // Store the largest inward continuation already seen in the row/column.
        int H[N],D[N];
        for(int i=0;i+gap<N;i++){
            int j=i+gap;
            H[i]=D[i]=0;
            if((red[word[i]]>>word[j])&1){
                H[i]=1+max(1,hi[j]); D[i]=1+max(1,lo[i]);
                if(max(H[i],D[i])>=10)return false;
            }
        }
        for(int i=0;i+gap<N;i++){
            lo[i]=max(lo[i],H[i]);hi[i+gap]=max(hi[i+gap],D[i]);
        }
    }
    return true;
}
long long nodes,limit;
int dfs(int a,int b,int rest){
    if(++nodes>limit)return -1;
    if(!rest)return complete(a,b)?1:0;
    bool left=a<=b;
    for(int pool=rest;pool;){
        int x=__builtin_ctz((unsigned)pool);
        pool &= ~tw[x];
        // Reversing the full order exchanges the two extreme twin classes.
        if(a==1 && b==0 && __builtin_ctz((unsigned)tw[x])<__builtin_ctz((unsigned)tw[l[0]]))continue;
        bool ok=true;
        if(left){
            l[a]=x;lm[a+1]=lm[a]|(1<<x);L[a][0]=0;
            for(int j=0;j<b;j++)if(!cell(a,j)){ok=false;break;}
        }else{
            r[b]=x;rm[b+1]=rm[b]|(1<<x);R[0][b]=0;
            for(int i=0;i<a;i++)if(!cell(i,b)){ok=false;break;}
        }
        if(ok){
            int z=dfs(a+left,b+!left,rest^(1<<x));
            if(z)return z;
        }
    }
    return 0;
}
int main(int argc,char**argv){
    limit=atoll(argv[1]);int h;
    while(scanf("%d",&h)==1){
        for(int i=0;i<N;i++){if(scanf("%d",B+i)!=1)return 2;red[i]=ALL^((1<<i)|B[i]);}
        for(int i=0;i<N;i++){
            tw[i]=0;for(int j=0;j<N;j++)if(B[i]==B[j])tw[i]|=1<<j;
        }
        memset(alpha,-1,sizeof(alpha));alpha[0]=0;nodes=0;
        int z=dfs(0,0,ALL);
        printf("%d %d %lld",h,z,nodes);
        if(z==1)for(int v:word)printf(" %d",v);
        puts("");fflush(stdout);
        if(z==1)break;
    }
}
'''
cc=next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",str(work/"order")],
               input=src,text=True,check=True)
(work/"order.cpp").write_text(src)
order=sorted(range(len(reps)),key=lambda i:(-reps[i][3],i))
inp=(work/"orders.in").read_text().splitlines()
t=time.monotonic()
with (work/"trial.in").open("w") as f:
    for i in order:f.write(inp[i]+"\n")
with (work/"trial.in").open() as f, (work/"trial.out").open("w") as out:
    try:
        subprocess.run([str(work/"order"),"250000"],stdin=f,stdout=out,timeout=240,check=True)
    except subprocess.TimeoutExpired:pass
results=[list(map(int,s.split())) for s in (work/"trial.out").read_text().splitlines()]
print("results by (edges, status): -1=budget 0=excluded 1=order",
      sorted(Counter((reps[h][3],z) for h,z,*_ in results).items()),
      "total nodes",sum(row[2] for row in results),"seconds",round(time.monotonic()-t,2),flush=True)
for h,z,n,*w in results:
    if z!=1:continue
    name,a,d,e,B=reps[h]
    def blue(i,j):return (B[i]>>j)&1
    p=(0,9,1,8,2,7,3,6,4,5)
    def cnt(q):
        return sum(not any(blue(J[i],J[j]) for i,j in zip(q,q[1:])) for J in combinations(w,10))
    cert=(cnt(p),cnt(tuple(9-i for i in p)),sum(blue(i,j)*blue(j,k)*blue(i,k) for i,j,k in combinations(w,3)))
    print("order",name,a,d,e,w,"certificate",cert)
```
