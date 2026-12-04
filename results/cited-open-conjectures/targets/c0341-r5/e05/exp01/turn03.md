```python
import subprocess, tempfile, time
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using P=vector<int>;
int rot(int d,int s=1){return d/3*3+(d%3+s+3)%3;}
vector<P> faces(const P&p){
    vector<P> f; U seen=0;
    for(int i=0;i<(int)p.size();i++)if(!(seen>>i&1)){
        P q;int d=i;do{q.push_back(d);seen|=U(1)<<d;d=rot(p[d]);}while(d!=i);
        f.push_back(q);
    }return f;
}
P canon(const P&p){
    int n=p.size();P best(n,100);
    for(int d=0;d<n;d++)for(int s:{1,-1}){
        int lab[36],order[36],key[36],t=0,cmp=0;fill(lab,lab+n,-1);
        auto add=[&](int a){for(int k=0;k<3;k++,a=rot(a,s)){lab[a]=t;order[t++]=a;}};
        add(d);
        for(int i=0;i<n;i++){
            int b=p[order[i]];if(lab[b]<0)add(b);key[i]=lab[b];
            if(!cmp){if(key[i]>best[i])break;if(key[i]<best[i])cmp=-1;}
            if(i==n-1 && cmp<0)copy(key,key+n,best.begin());
        }
    }return best;
}
vector<P> gen(int n){
    vector<P> level={{3,5,4,0,2,1}};
    while((int)level[0].size()<3*n){
        set<P> next;
        for(auto&p:level)for(auto&f:faces(p))for(int i=0;i<(int)f.size();i++)for(int j=i;j<(int)f.size();j++){
            P t=p;int q=t.size();t.resize(q+6);
            auto subdiv=[&](int d,int k){int e=t[d];t[d]=k;t[k]=d;t[e]=k+2;t[k+2]=e;};
            subdiv(f[i],q);subdiv(i==j?q+2:f[j],q+3);t[q+1]=q+4;t[q+4]=q+1;
            next.insert(canon(t));
        }level.assign(next.begin(),next.end());
    }return level;
}
int mask[2][35],nc[]={7,35};U allow[2][10][35],choices[64];
int pc(U x){return __builtin_popcountll(x);}
void tables(){
    int k=0;for(int x=0;x<128;x++)if(pc(x)==3)mask[1][k++]=x;
    for(int i=0;i<7;i++)mask[0][i]=(1<<i)|(1<<((i+2)%7))|(1<<((i+4)%7));
    for(int m=0;m<2;m++)for(int h=0;h<10;h++)for(int i=0;i<nc[m];i++)for(int j=0;j<nc[m];j++){
        int c=pc(mask[m][i]&mask[m][j]);
        if(h%2?c<=h/2:3-c<=h/2)allow[m][h][i]|=U(1)<<j;
    }
    for(int t=0;t<64;t++)for(int i=0;i<35;i++){
        int x=mask[1][i];if(!(t&~x&(x>>1)))choices[t]|=U(1)<<i;
    }
}
struct Core{
    int N,E,F, id;
    int a[18],b[18],u[18],v[18],x[18]{},adj[12][3],other[12][3],deg[12]{};
    int ord[18],L=0,dl[18],dr[18],rem[8],bud[56];bool zero[18]{};
    vector<int> tri[18];vector<array<int,18>> syms;
    U raw=0,orb=0,valid=0,pos=0,covered=0,seven=0,kg=0,fail=0;
    U cache[18][10]{},live=0;int slot=0,sol[12];
    Core(const P&p,int index):id(index){
        int D=p.size();N=D/3;E=D/2;auto fs=faces(p);F=fs.size();assert(F==2+N/2);
        int face[36],edge[36];
        for(int i=0;i<F;i++)for(int d:fs[i])face[d]=i;
        for(int d=0,i=0;d<D;d++)if(d<p[d]){
            int l=d/3,r=p[d]/3;u[i]=l;v[i]=r;a[i]=face[d];b[i]=face[p[d]];
            assert(l!=r&&a[i]!=b[i]);edge[d]=edge[p[d]]=i;
            other[l][deg[l]]=r;adj[l][deg[l]++]=i;other[r][deg[r]]=l;adj[r][deg[r]++]=i++;
        }
        for(int d=0;d<D;d++)for(int s:{1,-1}){
            int im[36],q[36];fill(im,im+D,-1);q[0]=0;im[0]=d;int t=1;bool ok=true;
            for(int j=0;j<t&&ok;j++)for(int l=0;l<2;l++){
                int h=q[j],y=l?p[h]:rot(h),z=l?p[im[h]]:rot(im[h],s);
                if(im[y]<0){im[y]=z;q[t++]=y;}else if(im[y]!=z)ok=false;
            }
            if(!ok)continue;assert(t==D);
            array<int,18> g{};bool non=false;for(int h=0;h<D;h++){g[edge[h]]=edge[im[h]];non|=edge[h]!=edge[im[h]];}
            if(non&&find(syms.begin(),syms.end(),g)==syms.end())syms.push_back(g);
        }
        for(bool ch=true;ch;){
            ch=false;int nb[8]={};
            for(int i=0;i<E;i++)if(!zero[i]){nb[a[i]]|=1<<b[i];nb[b[i]]|=1<<a[i];}
            for(int i=0;i<E;i++)if(!zero[i])for(int j=0;j<F;j++)if(j!=a[i]&&j!=b[i]&&!(nb[j]&~((1<<a[i])|(1<<b[i])))){
                zero[i]=true;ch=true;break;
            }
        }
        int nt=0;
        for(int i=0;i<F;i++)for(int j=i+1;j<F;j++)for(int k=j+1;k<F;k++){
            int shore=1<<i|1<<j|1<<k,pairs=0;P es;
            for(int h=0;h<E;h++)if(!zero[h]&&(shore>>a[h]&1)&&(shore>>b[h]&1)){
                es.push_back(h);pairs|=1<<(a[h]+b[h]);
            }
            if(pc(pairs)==3){for(int h:es)tri[h].push_back(nt);bud[nt++]=9;}
        }
        bool used[18]={};int dd[8]={};
        for(int i=0;i<E;i++)if(!zero[i]){dd[a[i]]++;dd[b[i]]++;}
        while(true){
            int ix=-1,best=-9999;
            for(int i=0;i<E;i++)if(!zero[i]&&!used[i]){
                int l=dd[a[i]],r=dd[b[i]],s=-100*min(l,r)-6*max(l,r)+(int)tri[i].size();
                if(s>best){best=s;ix=i;}
            }
            if(ix<0)break;used[ix]=true;ord[L]=ix;dl[L]=--dd[a[ix]];dr[L++]=--dd[b[ix]];
        }
        fill(rem,rem+F,9);
    }
    bool simple(){
        int g[12],nb[12]={};for(int i=0;i<N;i++)g[i]=i;
        auto root=[&](int i){while(i!=g[i])i=g[i];return i;};
        for(int i=0;i<E;i++)if(!x[i])g[root(u[i])]=root(v[i]);
        for(int i=0;i<E;i++)if(x[i]==1||x[i]==2){
            int l=root(u[i]),r=root(v[i]);if(l==r)return false;
            if(x[i]==1){if(nb[l]>>r&1)return false;nb[l]|=1<<r;nb[r]|=1<<l;}
        }return true;
    }
    template<int M> bool search(const U* dom,int left,int twins){
        if(!left)return true;
        int best=99,at=-1;U cand=0;
        for(int j=left;j;j&=j-1){
            int z=__builtin_ctz(j);U c=dom[z];if(M)c&=choices[twins];
            int n=pc(c);if(!n)return false;
            if(n<best){best=n;at=z;cand=c;}
        }
        if(!M&&left==(1<<N)-1)cand=1;
        left^=1<<at;
        for(;cand;cand&=cand-1){
            int i=__builtin_ctzll(cand);U next[12];memcpy(next,dom,N*sizeof(U));bool ok=true;
            for(int j=0;j<3;j++){int z=other[at][j];if((left>>z&1)&&!(next[z]&=allow[M][x[adj[at][j]]][i])){ok=false;break;}}
            int a=mask[M][i];if(ok&&search<M>(next,left,twins&~(a^(a>>1)))){sol[at]=a;return true;}
        }return false;
    }
    void test(){
        U hits=live;
        for(int j=0;j<E&&hits;j++)hits&=cache[j][x[j]];
        if(hits){covered++;return;}
        U d[12];fill(d,d+N,127);
        if(search<0>(d,(1<<N)-1,63))seven++;
        else{
            fill(d,d+N,(U(1)<<35)-1);
            if(!search<1>(d,(1<<N)-1,63)){
                if(fail++<3){printf("FAIL %d",id);for(int i=0;i<E;i++)printf(" %d",x[i]);puts("");fflush(stdout);}return;
            }kg++;
        }
        U bit=U(1)<<slot;slot=(slot+1)%64;live|=bit;
        for(int j=0;j<E;j++){
            int c=pc(sol[u[j]]&sol[v[j]]);
            for(int h=0;h<10;h++){
                bool ok=h%2?c<=h/2:3-c<=h/2;
                if(h==x[j])assert(ok);
                if(ok)cache[j][h]|=bit;else cache[j][h]&=~bit;
            }
        }
    }
    template<bool color> void dfs(int dep){
        if(dep==L){
            for(int j=0;j<F;j++)if(rem[j])return;
            raw++;
            for(auto&g:syms)for(int j=0;j<L;j++){
                int i=ord[j];if(x[i]<x[g[i]])break;if(x[i]>x[g[i]])return;
            }
            orb++;if(!simple())return;valid++;
            bool z=true;for(int i=0;i<E;i++)z&=x[i]>0;pos+=z;
            if(color)test();return;
        }
        int i=ord[dep],l=a[i],r=b[i],lo=0,hi=min(rem[l],rem[r]);
        if(!dl[dep])lo=max(lo,rem[l]);if(!dr[dep])lo=max(lo,rem[r]);
        for(int t:tri[i])hi=min(hi,bud[t]);
        for(int h=lo;h<=hi;h++){
            x[i]=h;rem[l]-=h;rem[r]-=h;for(int t:tri[i])bud[t]-=h;
            dfs<color>(dep+1);
            for(int t:tri[i])bud[t]+=h;rem[l]+=h;rem[r]+=h;
        }
    }
};
int main(int argc,char**argv){
    tables();int n=atoi(argv[1]),col=atoi(argv[2]);auto maps=gen(n);
    printf("MAPS %d %zu\n",n,maps.size());fflush(stdout);
    int end=min((int)maps.size(),atoi(argv[4]));
    for(int i=atoi(argv[3]);i<end;i++){
        Core c(maps[i],i);if(col)c.dfs<true>(0);else c.dfs<false>(0);
        printf("R %d %llu %llu %llu %llu %llu %llu %llu %llu\n",i,
         (unsigned long long)c.raw,(unsigned long long)c.orb,(unsigned long long)c.valid,(unsigned long long)c.pos,
         (unsigned long long)c.covered,(unsigned long long)c.seven,(unsigned long long)c.kg,(unsigned long long)c.fail);
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp)
    (w/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17","s.cpp","-o","s"],cwd=w,check=True)
    for n,color,limit in [(8,1,18),(12,0,100),(12,1,153)]:
        start=time.monotonic()
        try:
            s=subprocess.run([str(w/"s"),str(n),str(color),"0","999"],capture_output=True,timeout=limit,check=True).stdout
        except subprocess.TimeoutExpired as e:
            s=e.stdout or b""
        lines=s.decode().splitlines()
        rows=[list(map(int,l.split()[1:])) for l in lines if l.startswith("R ") and len(l.split())==10]
        print("n,color,secs",n,color,round(time.monotonic()-start,2),lines[:1],"finished maps",len(rows),
              "sums(raw,orbit,simple,positive,cached,C7-branch,KG-only,failed)",
              [sum(r[i] for r in rows) for i in range(1,9)],flush=True)
        if rows:
            print("largest three by simple count",sorted(rows,key=lambda r:-r[3])[:3],flush=True)
        print("failures", [l for l in lines if l.startswith("FAIL")][:10],flush=True)
```
