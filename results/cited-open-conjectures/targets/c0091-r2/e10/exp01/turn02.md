```python
import os, sys, shutil, tempfile, subprocess, time, sysconfig
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="h24-bfs-", dir=".")).resolve()
print("work:", work, "free MiB:", shutil.disk_usage(work).free // 2**20, flush=True)
for t in ("gap", "sage", "plantri", "gentourng", "geng", "genreg", "cubhamg", "obabel"):
    if shutil.which(t):
        print("additional tool:", t, shutil.which(t))
for p in (Path("/usr/include"), Path("/usr/local/include"), Path(sysconfig.get_paths()["purelib"])):
    if p.is_dir():
        print("related installed packages/headers:", p,
              [q.name for q in p.iterdir() if any(s in q.name.lower() for s in
               ("nauty", "bliss", "rdkit", "igraph", "pynaut", "graph_tool", "regina", "geng"))])
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
using namespace std;
using U=uint32_t;
int n;
U A[32];
int deg[32], code[32];
unsigned char adj[32][3];
long long countG,partial,checked,leaves;
FILE *out;
inline int bit(U x){return __builtin_ctz(x);}
inline int pack(int a,int b,int c){
    if(a>b)swap(a,b); if(b>c)swap(b,c); if(a>b)swap(a,b);
    return (a<<10)|(b<<5)|c;
}
inline void linkv(int u,int v){
    A[u]|=1u<<v; A[v]|=1u<<u;
    adj[u][deg[u]++]=v; adj[v][deg[v]++]=u;
}
inline void unlinkv(int u,int v){
    --deg[u]; --deg[v]; A[u]^=1u<<v; A[v]^=1u<<u;
}
struct Relabel{
    int lab[32], inv[32];
    inline void put(int p,int v){lab[v]=p;inv[p]=v;}
    bool smaller(int i,int k,int stop){
        if(i==stop)return false;
        int v=inv[i];
        if(deg[v]!=3)return false; // unknown row: defer this comparison
        int a=adj[v][0],b=adj[v][1],c=adj[v][2];
        int x=lab[a],y=lab[b],z=lab[c], fresh[3],nf=0;
        if(x<0){fresh[nf++]=a;x=k+nf-1;}
        if(y<0){fresh[nf++]=b;y=k+nf-1;}
        if(z<0){fresh[nf++]=c;z=k+nf-1;}
        int cmp=pack(x,y,z)-code[i];
        if(cmp)return cmp<0;
        if(i+1==stop)return false;
        if(nf==0)return smaller(i+1,k,stop);
        for(int j=0;j<nf;j++)put(k+j,fresh[j]);
        if(smaller(i+1,k+nf,stop))return true;
        if(nf==2){
            put(k,fresh[1]);put(k+1,fresh[0]);
            if(smaller(i+1,k+2,stop))return true;
        }
        for(int j=0;j<nf;j++)lab[fresh[j]]=-1;
        return false;
    }
    bool noncanon(int stop,int top){
        memset(lab,-1,sizeof lab);
        for(int r=0;r<top;r++)if(deg[r]==3){
            put(0,r);
            for(int j=0;j<3;j++){
                int a=adj[r][j],b=adj[r][(j+1)%3],c=adj[r][(j+2)%3];
                if(deg[a]!=3)continue;
                put(1,a);put(2,b);put(3,c);
                if(smaller(1,4,stop))return true;
                put(2,c);put(3,b);
                if(smaller(1,4,stop))return true;
                lab[a]=lab[b]=lab[c]=-1;
            }
            lab[r]=-1;
        }
        return false;
    }
};
void grow(int i,int top);
void advance(int i,int top){
    code[i]=pack(adj[i][0],adj[i][1],adj[i][2]);
    grow(i+1,top);
}
void choices(int i,int top,int d,int j){
    if(!d){advance(i,top);return;}
    for(int v=j;v<top;v++)if(deg[v]<3){
        linkv(i,v);choices(i,top,d-1,v+1);unlinkv(i,v);
    }
    if(top+d<=n){
        for(int k=0;k<d;k++)linkv(i,top+k);
        advance(i,top+d);
        for(int k=d-1;k>=0;k--)unlinkv(i,top+k);
    }
}
void grow(int i,int top){
    partial++;
    if(i==top && top<n)return;
    while(i<top && deg[i]==3){
        code[i]=pack(adj[i][0],adj[i][1],adj[i][2]);i++;
    }
    if(i==top && top<n)return;
    if(i==n || (i>=4 && (i<=10 || (i%2)==0))){
        Relabel r; checked++;
        if(i==n)leaves++;
        if(r.noncanon(i,top))return;
    }
    if(i==n){
        countG++;
        if(out)fwrite(adj,3,n,out);
        return;
    }
    choices(i,top,3-deg[i],i+1);
}
int main(int argc,char**argv){
    n=atoi(argv[1]);
    if(argc>2){out=fopen(argv[2],"wb");if(!out)return 2;}
    auto t=chrono::steady_clock::now();
    for(int k=1;k<=3;k++)linkv(0,k);
    code[0]=pack(1,2,3);
    grow(1,4);
    if(out && fclose(out))return 3;
    printf("n=%d census=%lld search-nodes=%lld canonical-checks=%lld complete-before-last-check=%lld seconds=%.3f\n",
       n,countG,partial,checked,leaves,chrono::duration<double>(chrono::steady_clock::now()-t).count());
}
'''
(work/"bfs.cpp").write_text(src)
subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", str(work/"bfs.cpp"),
                "-o", str(work/"bfs")], check=True)
for n, expected in [(4,1),(6,2),(8,5),(10,19),(12,85),(14,509),(16,4060),(18,41301)]:
    try:
        p = subprocess.run([str(work/"bfs"), str(n), str(work/f"c{n}.raw")],
                           capture_output=True, text=True, timeout=165, check=True)
    except subprocess.TimeoutExpired:
        print("incomplete:", n, "after 165 s", flush=True)
        break
    print(p.stdout.strip(), flush=True)
    assert f"census={expected} " in p.stdout
    assert (work/f"c{n}.raw").stat().st_size == 3*n*expected
```
