```python
from itertools import combinations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil, time

src = r'''
#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>
#include <cstring>
#include <cstdlib>
using namespace std;
using Row=array<int,16>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int nb[4],e,k[16],am[16],cost[16],xa[4],xc[4],sa,wa[9],wd[9];
Row A{},D{};
vector<int>M,opts,needs;
vector<Row>act;
bool ind(int h,int left,int n,int u){
    if(n+pc(left)>=10)return true;
    for(int j=h;j<(int)M.size();j++){
        int m=M[j];
        if(D[m]&&!(u&m)&&ind(j+1,left&am[m],n+D[m],u))return true;
    }
    return false;
}
int cmp(const Row&x,const Row&y,const Row&p){
    for(int m:M)if(x[p[m]]!=y[m])return x[p[m]]-y[m];
    return 0;
}
void finish(int sd,int loss){
    if(sd<sa)return;
    for(int u:M){
        int n=0;for(int m:M)if(u&m)n+=D[m];
        if(n<k[u])return;
    }
    for(int a:M)if(A[a])for(int t=0;t<4;t++)if(!(a>>t&1)&&!(nb[t]&a)){
        bool ok=false;for(int d:M)if(D[d]&&!(a&d)&&(d>>t&1))ok=true;
        if(!ok)return;
    }
    for(int u:needs){
        bool ok=false;for(int m:M)if((A[m]||D[m])&&(m&u)==u)ok=true;
        if(!ok)return;
    }
    for(auto&p:act){
        if(!cmp(A,A,p)&&cmp(D,D,p)<0)return;
        if(sd==sa&&(cmp(D,A,p)<0||(!cmp(D,A,p)&&cmp(A,D,p)<0)))return;
    }
    for(int u:M)if(ind(0,511^am[u],k[u],u))return;
    for(int m:wa)printf("%x",m);printf(" ");
    for(int m:wd)printf("%x",m);printf(" %d\n",81+e+sa-loss);
}
void drec(int i,int lo,int sd,int loss){
    if(i==9){finish(sd,loss);return;}
    if(sd+4*(9-i)<sa)return;
    for(int j=lo;j<(int)opts.size();j++){
        int m=opts[j],v=loss+cost[m];if(v>sa+e-10)continue;
        bool ok=true;for(int t=0;t<4;t++)if((m>>t&1)&&xc[t]>=9-pc(nb[t]))ok=false;
        if(!ok)continue;
        for(int t=0;t<4;t++)xc[t]+=(m>>t)&1;
        wd[i]=m;++D[m];drec(i+1,j,sd+k[m],v);--D[m];
        for(int t=0;t<4;t++)xc[t]-=(m>>t)&1;
    }
}
void side(int s){
    sa=s;for(auto&p:act)if(cmp(A,A,p)<0)return;
    for(int m:M){
        int v=0;for(int j=0;j<9;j++)if(wa[j]&m)v|=1<<j;
        am[m]=v;cost[m]=pc(v)-k[m];if(cost[m]<0)return;
    }
    for(int t=0;t<4;t++){
        xc[t]=pc(am[1<<t]);if(xc[t]+1>9-pc(nb[t]))return;
    }
    opts.clear();
    for(int d:M){
        bool ok=true;
        for(int t=0;t<4;t++)if(!(d>>t&1)&&!(nb[t]&d)){
            bool wit=false;for(int a:M)if(A[a]&&!(a&d)&&(a>>t&1))wit=true;
            if(!wit)ok=false;
        }
        if(ok)opts.push_back(d);
    }
    wd[0]=0;D[0]=1;drec(1,0,0,0);D[0]=0;
}
void arec(int i,int lo,int s){
    if(s>18-e||s+4*(9-i)<10-e)return;
    if(i==9){side(s);return;}
    for(int j=lo;j<(int)M.size();j++){
        int m=M[j];wa[i]=m;++A[m];arec(i+1,j,s+k[m]);--A[m];
    }
}
void profiles(int U){
    int z=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,z++)if(U>>z&1){
        nb[i]|=1<<j;nb[j]|=1<<i;++e;
    }
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)
        if(!(nb[i]>>j&1)&&!(nb[i]&nb[j]))needs.push_back((1<<i)|(1<<j));
    for(int m=0;m<16;m++){
        k[m]=pc(m);bool ok=true;for(int i=0;i<4;i++)if((m>>i&1)&&(nb[i]&m))ok=false;
        if(ok)M.push_back(m);
    }
    array<int,4> p={0,1,2,3};
    do{
        Row q{};for(int m=0;m<16;m++)for(int i=0;i<4;i++)if(m>>i&1)q[m]|=1<<p[i];
        bool ok=true;for(int i=0;i<4;i++)if(q[nb[i]]!=nb[p[i]])ok=false;
        if(ok)act.push_back(q);
    }while(next_permutation(p.begin(),p.end()));
    A[0]=1;wa[0]=0;arec(1,0,0);
}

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
        dl=1+max(1,R[i][j]);dr=1+max(1,L[i][j]);
        int mid=ALL^(lm[i+1]|rm[j+1]);
        if(dl+ac(mid&red[u])>=10||dr+ac(mid&red[v])>=10)return false;
    }
    L[i][j+1]=max(L[i][j],dl);R[i+1][j]=max(R[i][j],dr);
    return true;
}
bool complete(int a,int b){
    for(int i=0;i<a;i++)word[i]=l[i];
    for(int j=0;j<b;j++)word[N-1-j]=r[j];
    int hi[N]={},lo[N]={};
    for(int gap=1;gap<N;gap++){
        int H[N],D0[N];
        for(int i=0;i+gap<N;i++){
            int j=i+gap;H[i]=D0[i]=0;
            if((red[word[i]]>>word[j])&1){
                H[i]=1+max(1,hi[j]);D0[i]=1+max(1,lo[i]);
                if(max(H[i],D0[i])>=10)return false;
            }
        }
        for(int i=0;i+gap<N;i++){
            lo[i]=max(lo[i],H[i]);hi[i+gap]=max(hi[i+gap],D0[i]);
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
        int x=__builtin_ctz((unsigned)pool);pool&=~tw[x];
        if(a==1&&!b&&__builtin_ctz((unsigned)tw[x])<__builtin_ctz((unsigned)tw[l[0]]))continue;
        bool ok=true;
        if(left){
            l[a]=x;lm[a+1]=lm[a]|(1<<x);L[a][0]=0;
            for(int j=0;j<b;j++)if(!cell(a,j)){ok=false;break;}
        }else{
            r[b]=x;rm[b+1]=rm[b]|(1<<x);R[0][b]=0;
            for(int i=0;i<a;i++)if(!cell(i,b)){ok=false;break;}
        }
        if(ok){int z=dfs(a+left,b+!left,rest^(1<<x));if(z)return z;}
    }
    return 0;
}
int main(int argc,char**argv){
    if(argv[1][0]=='p'){profiles(atoi(argv[2]));return 0;}
    limit=atoll(argv[2]);int h;
    while(scanf("%d",&h)==1){
        for(int i=0;i<N;i++){if(scanf("%d",B+i)!=1)return 2;red[i]=ALL^((1<<i)|B[i]);}
        for(int i=0;i<N;i++){
            tw[i]=0;for(int j=0;j<N;j++)if(B[i]==B[j])tw[i]|=1<<j;
        }
        memset(alpha,-1,sizeof(alpha));alpha[0]=0;nodes=0;
        int z=dfs(0,0,ALL);printf("%d %d %lld",h,z,nodes);
        if(z==1)for(int v:word)printf(" %d",v);
        puts("");fflush(stdout);if(z==1)break;
    }
}
'''

def canonical(B):
    twin={}
    for i,b in enumerate(B):twin.setdefault(b,[]).append(i)
    C=list(twin.values())
    w=[len(c) for c in C]
    g=[sum(1<<j for j,c in enumerate(C) if B[d[0]]>>c[0]&1) for d in C]
    def label(P):
        while True:
            masks=[sum(1<<v for v in group) for group in P]
            Q=[]
            for cell in P:
                split={}
                for x in cell:
                    key=tuple((g[x]&s).bit_count() for s in masks)
                    split.setdefault(key,[]).append(x)
                Q.extend(split[k] for k in sorted(split))
            if len(Q)==len(P):break
            P=Q
        if all(len(c)==1 for c in P):
            q=[c[0] for c in P]
            return tuple((w[i],sum(1<<j for j,v in enumerate(q) if g[i]>>v&1)) for i in q)
        h=min((len(c),i) for i,c in enumerate(P) if len(c)>1)[1]
        return min(label(P[:h]+[[x],[v for v in P[h] if v!=x]]+P[h+1:]) for x in P[h])
    return label([[i for i in range(len(C)) if w[i]==s] for s in sorted(set(w))])

start=time.monotonic()
E=list(combinations(range(4),2))
classes=[("C4",45),("P4",41),("star",7),("matching",33),("P3_iso",9),("edge",1),("empty",0)]
# 01,02,03,12,13,23; C4=01+03+12+23.
with TemporaryDirectory(prefix="nonet_") as tmp:
    exe=str(Path(tmp)/"s")
    cc=next(shutil.which(x) for x in ("c++","g++","clang++") if shutil.which(x))
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],input=src,text=True,check=True)
    bykey={}
    counts={}
    for name,U in classes:
        T={p for h,p in enumerate(E) if U>>h&1}
        rows=subprocess.check_output([exe,"p",str(U)],text=True).splitlines()
        counts[name]=len(rows)
        for row in rows:
            a,d,e=row.split();m=[int(c,16) for c in a+d];B=[0]*22
            for i,j in combinations(range(22),2):
                if ((i-18,j-18) in T if i>=18 else
                    bool(m[i]&(1<<(j-18))) if j>=18 else i<9<=j and not(m[i]&m[j])):
                    B[i]|=1<<j; B[j]|=1<<i
            assert sum(b.bit_count() for b in B)==2*int(e) and max(b.bit_count() for b in B)<=9
            bykey.setdefault(canonical(B),(name,U,a,d,int(e),B))
    reps=list(bykey.values())
    print("profiles",counts,"distinct graphs",len(reps),
          "edges",sorted(Counter(x[4] for x in reps).items()),
          "twin classes",sorted(Counter(map(len,bykey)).items()),flush=True)
    assert list(counts.values())==[549,0,784,0,559,206,1178]
    pending=sorted(range(len(reps)),key=lambda i:(-reps[i][4],i))
    ruled=set()
    deadline=start+283
    for budget in (30000,300000,3000000,30000000):
        if not pending or time.monotonic()>=deadline:break
        data="".join(f"{h} "+" ".join(map(str,reps[h][-1]))+"\n" for h in pending)
        try:
            txt=subprocess.run([exe,"s",str(budget)],input=data,capture_output=True,text=True,
                               timeout=max(1,deadline-time.monotonic()),check=True).stdout
        except subprocess.TimeoutExpired as ex:
            txt=(ex.stdout or b"").decode()
        rr=[list(map(int,s.split())) for s in txt.splitlines() if len(s.split())>=3]
        ruled.update(h for h,z,*_ in rr if z==0)
        print("budget",budget,"results",sorted(Counter((reps[h][4],z) for h,z,*_ in rr).items()),
              "nodes",sum(r[2] for r in rr),"elapsed",round(time.monotonic()-start,2),flush=True)
        for h,z,n,*w in rr:
            if z!=1:continue
            name,U,a,d,e,B=reps[h]
            def blue(i,j):return (B[i]>>j)&1
            p=(0,9,1,8,2,7,3,6,4,5)
            def cnt(q):
                return sum(not any(blue(J[i],J[j]) for i,j in zip(q,q[1:])) for J in combinations(w,10))
            cert=(cnt(p),cnt(tuple(9-i for i in p)),sum(blue(i,j)*blue(j,k)*blue(i,k) for i,j,k in combinations(w,3)))
            print("WITNESS",name,U,a,d,w,"certificate",cert,flush=True)
            assert cert==(0,0,0)
            raise SystemExit
        pending=[h for h in pending if h not in ruled]
    print("excluded",len(ruled),"remaining",len(pending),"remaining by edges",sorted(Counter(reps[i][4] for i in pending).items()))
    if len(pending)<=100:
        print("remaining profiles",[(i,*reps[i][:5]) for i in pending])
```
