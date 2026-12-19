```python
import subprocess, tempfile
from pathlib import Path
import networkx as nx

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdio>
#include <vector>
using namespace std;
using P=array<int,7>;
using Counts=array<long long,6>;
int G[18],K[7],n,Q,dil[128],F[7],tax[128],same[128][128],crossrel[128][128];
int tr[5040][128],ns,m,id;
vector<int>T,choices[128];
Counts cnt{},total{};
long long ticks=0;
bool expired=false;
auto start=chrono::steady_clock::now();
double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
int pc(int s){return __builtin_popcount((unsigned)s);}
int lo(int s){return __builtin_ctz((unsigned)s);}
void push(int s){
    for(int q=s;q;q&=q-1)G[lo(q)]|=1<<n;
    G[n++]=s;
}
void pop(){--n;for(int q=G[n];q;q&=q-1)G[lo(q)]^=1<<n;}
int component(int s){
    int u=s&-s,t=u;
    while(t){int x=lo(t);t&=t-1;int a=G[x]&s&~u;t|=a;u|=a;}
    return u;
}
bool hard(int s){
    while(pc(s)>=4){
        bool removed=false;
        for(int q=s;q;q&=q-1){
            int x=lo(q),a=G[x]&s;
            if(!a){s^=1<<x;removed=true;continue;}
            for(int b=a;b;b&=b-1){int y=lo(b);
                if(!(a&~(G[y]|1<<y))){s^=1<<x;removed=true;goto next;}
            }
        }
        if(!removed)return true;
        next:;
    }
    return false;
}
bool path(int x,int free,int left){
    int q=G[x]&free;
    if(left==2)return q!=0;
    for(;q;q&=q-1){int y=lo(q);if(path(y,free&~G[x]&~(1<<y),left-1))return true;}
    return false;
}
bool newpath(){
    // Start at the new vertex, or prepend one or two old vertices.
    int x=n-1,U=(1<<x)-1;
    if(path(x,U,6))return true;
    for(int q=G[x];q;q&=q-1){
        int a=lo(q),free=U&~(G[a]|1<<a);
        if(path(x,free,5))return true;
        for(int b=G[a]&U&~G[x];b;b&=b-1){
            int y=lo(b);
            if(path(x,free&~(G[y]|1<<y),4))return true;
        }
    }
    return false;
}
bool mobile(){
    int w[18],z[18];
    for(int i=0;i<n;i++)w[i]=Q&~(G[i]|1<<i);
    for(;;){
        bool stable=true;
        for(int i=0;i<n;i++){
            int t=w[i];
            for(int q=G[i]|1<<i;q&&t;q&=q-1)t&=dil[w[lo(q)]];
            if(!t)return false;
            z[i]=t;stable&=t==w[i];
        }
        if(stable)return true;
        copy(z,z+n,w);
    }
}
bool resist(int U){
    int w[18][18],r[18][18],tmp[18][18],N[18];
    for(int i=0;i<n;i++)N[i]=G[i]|1<<i;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(w[i][j]=U&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            int a=w[i][j];for(int q=a;q;q&=q-1)a|=G[lo(q)];
            r[i][j]=r[j][i]=a&U;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int a=U;for(int q=N[i];q&&a;q&=q-1)a&=r[lo(q)][j];tmp[i][j]=a;
        }
        bool stable=true;
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            int a=w[i][j];for(int q=N[j];q&&a;q&=q-1)a&=tmp[i][lo(q)];
            if(!a)return false;
            stable&=a==w[i][j];w[i][j]=w[j][i]=a;
        }
        if(stable)return true;
    }
}
int bad(int test,bool early){
    int V=(1<<n)-1,z=0;
    for(int q=test;q;q&=q-1){int x=lo(q);
        if(!hard(V&~(G[x]|1<<x))){z|=1<<x;if(early)break;}
    }
    return z;
}
bool canon(int k){
    for(int j=1;j<ns;j++){
        int a[7];for(int i=0;i<k;i++)a[i]=tr[j][F[i]];
        sort(a,a+k);if(lexicographical_compare(a,a+k,F,F+k))return false;
    }
    return true;
}
void entrances(){
    int base=n,U=(1<<n)-1,sat=0;
    for(int i=0;i<n;i++)if(pc(G[i])+(i>=8?tax[F[i-8]]:0)>=7)sat|=1<<i;
    bool any=false;
    for(int u:T){
        if(u&sat)continue;
        int must=0,opt=0;bool ok=true;
        for(int j=0;j<m;j++){
            int r=crossrel[F[j]][u];
            if(!r){ok=false;break;}
            if(r==2)must|=1<<(8+j);
            if(r==3)opt|=1<<(8+j);
        }
        if(!ok||(must&sat))continue;
        opt&=~sat;
        for(int s=opt;;s=(s-1)&opt){
            int t=u|must|s;
            if(pc(t)<=6){
                push(t);
                if(!newpath()){
                    push(1<<base);
                    if(!newpath()){
                        ++cnt[3];
                        if(resist(U)){
                            ++cnt[4];any=true;
                            if(total[4]+cnt[4]<=12){
                                printf("surviving row atlas=%d m=%d F",id,m);
                                for(int j=0;j<m;j++)printf(" %d",F[j]);
                                printf(" petalGraph");
                                for(int j=0;j<m;j++)printf(" %d",(G[8+j]>>8)&((1<<m)-1));
                                printf(" entranceMask=%d\n",t);
                            }
                        }
                    }
                    pop();
                }
                pop();
            }
            if(!s)break;
        }
    }
    cnt[5]+=any;
}
void gen(int k,int minT,int inherited){
    if(((++ticks&8191)==0)&&secs()>243)expired=true;
    if(expired)return;
    const int V=(1<<n)-1;
    int forbid=0,require=0;
    for(int i=0;i<n;i++)if(pc(G[i])+(i>=8?tax[F[i-8]]:0)>=7)forbid|=1<<i;
    if(k==m-1){
        // Seeing a bad guard leaves its residual unchanged.
        forbid|=inherited;
        if(forbid&128)return;
        forbid|=bad(V&~(forbid|128),false);
        // A petal fold reduces to a previously excluded smaller-active half.
        // The last petal must distinguish every directed fold still present.
        for(int i=8;i<n;i++)for(int q=G[i]&~255;q;q&=q-1){
            int j=lo(q);
            if(!(G[i]&~(G[j]|1<<j))){require|=1<<i;forbid|=1<<j;}
        }
        if(require&forbid)return;
    }
    auto &ts=choices[forbid&127];
    for(auto it=lower_bound(ts.begin(),ts.end(),minT);it!=ts.end();++it){
        int t=*it,need=require,opt=0;bool ok=true;
        for(int j=0;j<k;j++){
            int r=same[t][F[j]],b=1<<(8+j);
            if(!r||((require&b)&&r==1)){ok=false;break;}
            if(r==2)need|=b;
            if(r==3)opt|=b;
        }
        if(!ok||(need&forbid))continue;
        opt&=~(need|forbid);
        F[k]=t;
        if(k<=2&&!canon(k+1))continue;
        for(int a=opt;;a=(a-1)&opt){
            int s=128|t|need|a;
            if(pc(s)+tax[t]<=7){
                push(s);
                if(k==m-1){
                    bool fold=false;
                    int x=n-1;
                    for(int q=s&~255;q&&!fold;q&=q-1){
                        int j=lo(q);
                        fold=!(G[x]&~(G[j]|1<<j))||!(G[j]&~(G[x]|1<<x));
                    }
                    if(!fold&&!bad(((1<<n)-1)&~s,true)&&component((1<<n)-1)==(1<<n)-1&&canon(m)){
                        ++cnt[0];
                        if(!newpath()){
                            ++cnt[1];
                            if(resist((1<<n)-1)){++cnt[2];entrances();}
                        }
                    }
                }else if(k<2||!newpath()){
                    int keep=k==m-3?bad((1<<n)-1,false):(inherited&s);
                    gen(k+1,t,keep);
                }
                pop();
            }
            if(!a||expired)break;
        }
        if(expired)return;
    }
}
bool setup(){
    n=7;copy(K,K+7,G);
    for(int i=0;i<7;i++)if(path(i,127^(1<<i),6))return false;
    Q=0;
    for(int q=127;q;){int c=component(q);if(hard(c))Q=c;q^=c;}
    if(!Q)return false;
    dil[0]=0;
    for(int s=1;s<128;s++){int i=lo(s);dil[s]=Q&(dil[s&(s-1)]|G[i]|1<<i);}
    ns=0;P p={0,1,2,3,4,5,6};
    do{
        bool ok=true;
        for(int i=0;i<7&&ok;i++)for(int j=0;j<i;j++)
            if(((K[i]>>j)^(K[p[i]]>>p[j]))&1){ok=false;break;}
        if(ok){int*r=tr[ns++];r[0]=0;for(int s=1;s<128;s++)r[s]=r[s&(s-1)]|1<<p[lo(s)];}
    }while(next_permutation(p.begin(),p.end()));
    T.clear();push(0);
    for(int t=1;t<127;t++){
        push(128|t);if(!newpath()&&mobile())T.push_back(t);pop();
    }
    int emptyRel[128]={};
    for(int t:T){
        push(128|t);
        for(int b=0;b<2;b++){push(128|(b<<8));if(!newpath()&&mobile())emptyRel[t]|=1<<b;pop();}
        pop();
        tax[t]=emptyRel[t]==2?7-m:0;
    }
    for(int t:T){
        push(128|t);
        for(int u:T)if(u>=t){
            int r=0;
            for(int b=0;b<2;b++){
                push(128|u|(b<<8));
                if(!newpath()&&mobile()){
                    bool ok=m==7;
                    for(int c=0;c<4&&!ok;c++)
                        if((emptyRel[t]>>(c&1)&1)&&(emptyRel[u]>>(c>>1)&1)){
                            push(128|(c<<8));ok=!newpath()&&mobile();pop();
                        }
                    if(ok)r|=1<<b;
                }
                pop();
            }
            same[u][t]=same[t][u]=r;
            // Add opposite root first, then its single marked petal.
            push(0);r=0;
            for(int b=0;b<2;b++){
                push((1<<9)|u|(b<<8));
                if(!newpath()&&mobile())r|=1<<b;
                pop();
            }
            pop();crossrel[t][u]=crossrel[u][t]=r;
        }
        pop();
    }
    for(int s=0;s<128;s++){
        choices[s].clear();
        for(int t:T)if(!(s&t)&&(m==7||emptyRel[t])&&1+pc(t)+tax[t]<=7)choices[s].push_back(t);
    }
    return true;
}
struct Core{int id,cy;P a;};
int main(){
    vector<Core> cores;Core v;
    while(scanf("%d%d",&v.id,&v.cy)==2){
        for(int&i:v.a)if(scanf("%d",&i)!=1)return 1;
        cores.push_back(v);
    }
    vector<bool> eligible(cores.size(),true);
    for(m=5;m<=7;m++){
        total={};int done=0,cyc=0;vector<int> okids;
        for(size_t j=0;j<cores.size();j++){
            if(!eligible[j])continue;
            auto &c=cores[j];id=c.id;copy(c.a.begin(),c.a.end(),K);
            if(!setup()){eligible[j]=false;continue;}
            cnt={};gen(0,1,0);
            if(expired){printf("cutoff in atlas=%d (not counted)\n",id);break;}
            for(int i=0;i<6;i++)total[i]+=cnt[i];
            done++;cyc+=c.cy;okids.push_back(id);
            if(cnt[5])eligible[j]=false; // Do not assume a fold is excluded in the next pass.
            if(c.cy||cnt[5]||done%50==0){
                printf("m=%d atlas=%d done=%d C6done=%d seconds=%.1f cumulative",m,id,done,cyc,secs());
                for(auto z:total)printf(" %lld",z);puts("");fflush(stdout);
            }
        }
        printf("FINAL m=%d eligibleProcessed=%d C6cores=%d [allGuards,P6free,resistant,pathRows,evasionRows,halvesWithRow]",m,done,cyc);
        for(auto z:total)printf(" %lld",z);puts("");
        if(expired){printf("exact completed atlas IDs for last pass:");for(auto z:okids)printf(" %d",z);puts("");break;}
    }
}
'''
entries=[]
for i,g in enumerate(nx.graph_atlas_g()):
    if len(g)!=7: continue
    c=any(nx.is_connected(h) and all(d==2 for _,d in h.degree())
          for x in g for h in [g.subgraph(set(g)-{x})])
    entries.append(((not c,-g.number_of_edges(),i),
                    f"{i} {int(c)} "+" ".join(str(sum(1<<v for v in g[j])) for j in range(7))))
inp="\n".join(s for _,s in sorted(entries))+"\n"
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"halves.cpp";p.write_text(src)
    exe=Path(d)/"halves"
    subprocess.run(["c++","-std=c++17","-O3",str(p),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input=inp,text=True,check=True)
```
