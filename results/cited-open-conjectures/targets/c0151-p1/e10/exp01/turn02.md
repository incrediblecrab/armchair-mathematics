```python
import os, tempfile, subprocess
from pathlib import Path

wd = Path(tempfile.mkdtemp(prefix="ten_cell_"))
print("workspace", wd, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
using Rows=array<int,10>;
using Part=array<int,10>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return __builtin_ctz((unsigned)x);}
Rows decode(U c,int n){
    Rows a{}; for(int j=1,k=0;j<n;j++)for(int i=0;i<j;i++,k++)
        if((c>>k)&1){a[i]|=1<<j;a[j]|=1<<i;}
    return a;
}
// Equitable refinement, with cells ordered invariantly by neighbor counts.
void refine(const Rows&a,Part& p,int& k){
    for(int s=0;s<k;s++){
        int splitter=p[s];
        for(int t=0;t<k;t++){
            int cell=p[t]; if(!(cell&(cell-1)))continue;
            int buckets[11]={},l=0;
            for(int z=cell;z;z&=z-1){int i=lo(z);buckets[pc(a[i]&splitter)]|=1<<i;}
            for(int z:buckets)l+=(z!=0);
            if(l==1)continue;
            for(int j=k-1;j>t;j--)p[j+l-1]=p[j];
            int b=t;for(int z:buckets)if(z)p[b++]=z;
            k+=l-1;
            // A split may change an already processed splitter.
            refine(a,p,k);return;
        }
    }
}
U search(const Rows&a,Part p,int k,int n){
    if(k==n){
        U c=0;for(int j=1,h=0;j<n;j++)for(int i=0;i<j;i++,h++)
            if(a[lo(p[j])]&p[i])c|=U(1)<<h;
        return c;
    }
    int t=-1;
    for(int j=0;j<k;j++)if(pc(p[j])>1 && (t<0||pc(p[j])<pc(p[t])))t=j;
    U best=~U(0);int seen=0;
    for(int z=p[t];z;z&=z-1){
        int i=lo(z),bit=1<<i;bool twin=false;
        for(int v=seen;v;v&=v-1){int j=lo(v);
            if(((a[i]^a[j])&~(bit|(1<<j)))==0){twin=true;break;}}
        if(twin)continue;
        seen|=bit;Part q=p;
        for(int j=k-1;j>t;j--)q[j+1]=q[j];
        q[t]=bit;q[t+1]=p[t]^bit;int h=k+1;
        refine(a,q,h);best=min(best,search(a,q,h,n));
    }return best;
}
U canonical_if_parent(const Rows&a,int n){
    Part p{};int k=1;p[0]=(1<<n)-1;refine(a,p,k);
    // Deleting any vertex of the first stable cell supplies a parent, so
    // accepting only extensions into this cell cannot lose an isomorphism class.
    if(!(p[0]&(1<<(n-1))))return ~U(0);
    return search(a,p,k,n);
}
bool conn(const Rows&a,int n,bool complement){
    int full=(1<<n)-1,seen=1,todo=1;
    while(todo){int i=lo(todo);todo&=todo-1;
        int fresh=(complement?~a[i]:a[i])&full&~seen;
        todo|=fresh;seen|=fresh;}
    return seen==full;
}
bool color(const Rows&a,int left,int x,int y,int z){
    if(!left)return true;
    int i=-1,best=-1;
    for(int t=left;t;t&=t-1){int j=lo(t),b=a[j];
        int score=16*((bool)(b&x)+(bool)(b&y)+(bool)(b&z))+pc(b&left);
        if(score>best){i=j;best=score;}}
    int b=a[i],bit=1<<i,L=left^bit;
    return (!(b&x)&&color(a,L,x|bit,y,z))||
           (x&&!(b&y)&&color(a,L,x,y|bit,z))||
           (y&&!(b&z)&&color(a,L,x,y,z|bit));
}
bool saturated(const Rows&a,int n){
    for(int j=1;j<n;j++)for(int i=0;i<j;i++)if(!(a[i]&(1<<j))){
        int c=a[i]&a[j];bool blocked=false;
        for(int z=c;z;z&=z-1)if(a[lo(z)]&c){blocked=true;break;}
        if(!blocked)return false;
    }return true;
}
bool twins(const Rows&a,int n){
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(a[i]==a[j])return true;
    return false;
}
int main(int argc,char**argv){
    int stop=atoi(argv[1]);vector<U> prev{0};
    for(int n=2;n<=stop;n++){
        unordered_set<U> next; next.reserve(prev.size()*(n<9?5:12));
        int maxmask=1<<(n-1);
        for(U c:prev){
            Rows a=decode(c,n-1);bool ind[512],tf[512];ind[0]=tf[0]=true;
            int deg[10];for(int i=0;i<n-1;i++)deg[i]=pc(a[i]);
            for(int x=0;x<maxmask;x++){
                if(x){int i=lo(x),t=x&(x-1);ind[x]=ind[t]&&!(a[i]&t);
                    tf[x]=tf[t]&&ind[a[i]&t];}
                if(!tf[x])continue;
                int d=pc(x);bool ok=true;
                for(int i=0;i<n-1;i++)if(d>deg[i]+((x>>i)&1)){ok=false;break;}
                if(!ok)continue;
                Rows b=a;b[n-1]=x;
                for(int z=x;z;z&=z-1)b[lo(z)]|=maxmask;
                U h=canonical_if_parent(b,n);if(h!=~U(0))next.insert(h);
            }
        }
        prev.assign(next.begin(),next.end());sort(prev.begin(),prev.end());
        ofstream all("all"+to_string(n)+".bin",ios::binary);
        all.write((char*)prev.data(),8*prev.size());
        ofstream out("res"+to_string(n)+".bin",ios::binary);
        int nonmax=0,res=0,satres=0;
        for(U c:prev){Rows a=decode(c,n);bool sat=saturated(a,n);
            nonmax+=!sat;
            if(twins(a,n)||!conn(a,n,false)||!conn(a,n,true)||
               color(a,(1<<n)-1,0,0,0))continue;
            if(sat){satres++;continue;}res++;out.write((char*)&c,8);
        }
        cout<<"n "<<n<<" all "<<prev.size()<<" nonmax "<<nonmax
            <<" residual-nonmax "<<res<<" residual-saturated "<<satres<<endl;
        if(n==6 && (prev.size()!=120||nonmax!=116||res!=0))return 2;
        if(n==7 && (prev.size()!=685||nonmax!=678||res!=12))return 3;
    }
}
'''
(wd/"enum.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","enum.cpp","-o","enum"],cwd=wd,check=True)
try:
    r = subprocess.run(["./enum","10"],cwd=wd,timeout=265)
    print("enumerator exit", r.returncode)
except subprocess.TimeoutExpired:
    print("completed levels", sorted(p.name for p in wd.glob("all*.bin")))
```
