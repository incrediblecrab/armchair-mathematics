```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
using namespace std;
using U = uint32_t;
using M = uint64_t;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
int lm(M x){return __builtin_ctzll(x);}
U bit(int i){return U(1)<<i;}
M eb(int i){return M(1)<<i;}
constexpr int V=24, E=36;
int n;
U a[V];
long long hist[5], visits;
bool stopflag;
auto start=chrono::steady_clock::now();
double seconds(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}

// A rooted BFS code is the sequence of sorted neighbor-label lists.
// Prune only on a strictly better code through fully determined rows.
int lab[V],ordr[V];
bool better(int r,int end,int next){
    if(r==end)return false;
    int u=ordr[r];
    if(pc(a[u])!=3-(u==0))return false;
    int fresh[3],nf=0;
    U row=0;
    for(U t=a[u];t;t&=t-1){
        int v=lo(t);
        if(lab[v]<0)fresh[nf++]=v;else row|=bit(lab[v]);
    }
    for(int k=0;k<nf;k++)row|=bit(next+k);
    U diff=row^a[r];
    if(diff)return !!(row&(diff&-diff));
    if(r+1==end)return false;
    if(nf>2)abort();
    for(int k=0;k<nf;k++){lab[fresh[k]]=next+k;ordr[next+k]=fresh[k];}
    bool found=better(r+1,end,next+nf);
    if(!found && nf==2){
        int v=fresh[0],w=fresh[1];
        bool twins=pc(a[v])==3 && pc(a[w])==3 &&
                   !((a[v]^a[w])&~(bit(v)|bit(w)));
        if(!twins){
            swap(lab[v],lab[w]);swap(ordr[next],ordr[next+1]);
            found=better(r+1,end,next+nf);
        }
    }
    for(int k=0;k<nf;k++)lab[fresh[k]]=-1;
    return found;
}

int m,u0[E],v0[E],color[E],uses[6];
U ends[E],dom[E];
M near1[E],near2[E],boundary;
bool solve(M left,int k){
    if(!left)return true;
    int i=-1,score=100000;
    for(M t=left;t;t&=t-1){
        int j=lm(t);
        int s=128*pc(dom[j])-12*!!(boundary&eb(j))-__builtin_popcountll(near2[j]&left);
        if(s<score){score=s;i=j;}
    }
    for(U ds=dom[i];ds;ds&=ds-1){
        int c=lo(ds);
        if(c==1 && !uses[0] && !uses[1])continue;
        if(c>2 && c!=2+k && !uses[c]){
            bool first=true;
            for(int d=(c<2+k?2:2+k);d<c;d++)if(!uses[d])first=false;
            if(!first)continue;
        }
        U b=bit(c);
        M removed=0;
        bool ok=true;
        for(M t=(c<2?near1[i]:near2[i])&left;t;t&=t-1){
            int j=lm(t);
            if(dom[j]&b){
                dom[j]^=b;removed|=eb(j);
                if(!dom[j]){ok=false;break;}
            }
        }
        color[i]=c;uses[c]++;
        if(ok && solve(left^eb(i),k))return true;
        uses[c]--;
        for(;removed;removed&=removed-1)dom[lm(removed)]|=b;
    }
    return false;
}
void test(){
    m=0;boundary=0;
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)if(a[u]&bit(v)){
        u0[m]=u;v0[m]=v;ends[m]=bit(u)|bit(v);
        if(ends[m]&a[0])boundary|=eb(m);
        m++;
    }
    for(int i=0;i<m;i++){
        near1[i]=near2[i]=0;
        for(int j=0;j<m;j++)if(i!=j){
            if(ends[i]&ends[j])near1[i]|=eb(j);
            if((ends[i]|a[u0[i]]|a[v0[i]])&ends[j])near2[i]|=eb(j);
        }
    }
    for(int k=1;k<=4;k++){
        fill(uses,uses+6,0);
        for(int i=0;i<m;i++)dom[i]=(boundary&eb(i))?bit(2+k)-1:63;
        if(!solve(eb(m)-1,k))continue;
        U visible=0;
        for(int c=0;c<6;c++){
            U vertices=0;int sz=0;
            for(int i=0;i<m;i++)if(color[i]==c){
                if(vertices&ends[i])abort();
                vertices|=ends[i];sz++;
                if(c>=2 && (boundary&eb(i)))visible|=bit(c);
            }
            if(c>=2){
                int inside=0;
                for(int i=0;i<m;i++)inside+=((ends[i]&vertices)==ends[i]);
                if(inside!=sz)abort();
            }
        }
        if(pc(visible)!=k)abort();
        if(++hist[k]==1 && k>=3){
            printf("NEW b=%d, root 0; lex edges and colors:",k);
            for(int i=0;i<m;i++)printf(" %d-%d:%d",u0[i],v0[i],color[i]);
            puts("");fflush(stdout);
        }
        if(k==4)stopflag=true;
        return;
    }
    abort();
}
void search(int len);
void add(int len,int v,int d,int fresh,U chosen){
    int nl=len+fresh;
    for(int i=len;i<nl;i++)chosen|=bit(i);
    a[v]|=chosen;
    for(U t=chosen;t;t&=t-1)a[lo(t)]|=bit(v);
    search(nl);
    for(U t=chosen;t;t&=t-1)a[lo(t)]^=bit(v);
    a[v]^=chosen;
}
void search(int len){
    if(stopflag)return;
    if((++visits&65535)==0 && seconds()>265){stopflag=true;return;}
    int v=0;
    while(v<len && pc(a[v])==3-(v==0))v++;
    if(v==len && len<n)return;
    if(v>1 && better(0,v,1))return;
    if(v==len){test();return;}
    int d=3-(v==0)-pc(a[v]);
    U avail=0;
    for(int i=v+1;i<len;i++)if(pc(a[i])<3 && !(a[v]&bit(i)))avail|=bit(i);
    if(d>2)abort();
    if(len+d<=n)add(len,v,d,d,0);
    for(U t=avail;t;t&=t-1){
        int i=lo(t);
        if(len+d-1<=n)add(len,v,d,d-1,bit(i));
        if(d==2)for(U s=t&(t-1);s;s&=s-1)add(len,v,d,0,bit(i)|bit(lo(s)));
    }
}
int main(){
    for(int p: {13,15,17,19,21}){
        n=p;visits=0;fill(hist,hist+5,0);
        fill(lab,lab+V,-1);lab[0]=ordr[0]=0;
        search(1);
        printf("p=%d %s b=1,2,3,4: %lld %lld %lld %lld; %.1fs\n",
               n,stopflag?"PARTIAL":"EXHAUSTIVE",hist[1],hist[2],hist[3],hist[4],seconds());
        fflush(stdout);
        if(stopflag)break;
    }
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        cpp, exe = Path(td)/"census.cc", Path(td)/"census"
        cpp.write_text(src)
        subprocess.run([cc,"-std=c++17","-O3","-march=native",str(cpp),"-o",str(exe)],check=True)
        subprocess.run([str(exe)],check=True,timeout=282)
else:
    print("C++ compiler unavailable")
```
