```python
from pathlib import Path
import tempfile, subprocess, time, json
from collections import Counter

start = time.monotonic()
w = Path(tempfile.mkdtemp(prefix="h24-shards-", dir=".")).resolve()
print("shard workspace:", w, flush=True)
src = r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <climits>
using namespace std;
using U=uint32_t;
using LL=long long;
constexpr int MAX=32;
int n,modulus,lo,hi,res;
bool active;
LL prefixes,tot[1024][4];
U A[MAX];
int deg[MAX],code[MAX];
unsigned char adj[MAX][3];
inline U B(int x){return 1u<<x;}
inline int bit(U x){return __builtin_ctz(x);}
inline int pack(int a,int b,int c){
    if(a>b)swap(a,b);if(b>c)swap(b,c);if(a>b)swap(a,b);
    return (a<<10)|(b<<5)|c;
}
inline void linkv(int u,int v){
    A[u]|=B(v);A[v]|=B(u);adj[u][deg[u]++]=v;adj[v][deg[v]++]=u;
}
inline void unlinkv(int u,int v){--deg[u];--deg[v];A[u]^=B(v);A[v]^=B(u);}
struct Relabel{
    int lab[MAX],inv[MAX];
    inline void put(int p,int v){lab[v]=p;inv[p]=v;}
    bool smaller(int i,int k,int stop){
        if(i==stop)return false;
        int v=inv[i];if(deg[v]!=3)return false;
        int a=adj[v][0],b=adj[v][1],c=adj[v][2];
        int x=lab[a],y=lab[b],z=lab[c],f[3],nf=0;
        if(x<0){f[nf++]=a;x=k+nf-1;}
        if(y<0){f[nf++]=b;y=k+nf-1;}
        if(z<0){f[nf++]=c;z=k+nf-1;}
        int cmp=pack(x,y,z)-code[i];if(cmp)return cmp<0;
        if(i+1==stop)return false;
        if(!nf)return smaller(i+1,k,stop);
        for(int j=0;j<nf;j++)put(k+j,f[j]);
        if(smaller(i+1,k+nf,stop))return true;
        if(nf==2){
            put(k,f[1]);put(k+1,f[0]);
            if(smaller(i+1,k+2,stop))return true;
        }
        for(int j=0;j<nf;j++)lab[f[j]]=-1;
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
// FFqbG is a triangular prism with one edge of a triangle subdivided.
// Test the unsubdivided triangle, its three mates, and the subdivision vertex.
bool hasF(){
    if(n<7 || !(A[1]&B(2)))return false; // a triangle wins BFS row 1 if any exists
    for(int x=0;x<n;x++)for(int j=0;j<3;j++){
        int y=adj[x][j];if(y<=x)continue;
        U zz=A[x]&A[y]&~((B(y)<<1)-1);
        while(zz){
            int z=bit(zz);zz&=zz-1;
            U tri=B(x)|B(y)|B(z);
            int m[3]={bit(A[x]&~tri),bit(A[y]&~tri),bit(A[z]&~tri)};
            U mates=B(m[0])|B(m[1])|B(m[2]);
            if(__builtin_popcount(mates)!=3)continue;
            for(int k=0;k<3;k++){
                int t=m[k],a=m[(k+1)%3],b=m[(k+2)%3];
                if((A[t]&B(a))&&(A[t]&B(b))&&(A[a]&A[b]&~(tri|mates)))return true;
            }
        }
    }
    return false;
}
int c[MAX],nt[MAX],tab[16],pair1[MAX][3],pair2[MAX][3];
bool colour(int v,int cap){
    if(v==n)return true;
    const auto *e=adj[v];
    int d=cap&~(c[e[0]]|c[e[1]]|c[e[2]]);
    switch(nt[v]){
        case 3:d&=tab[c[pair1[v][2]]|c[pair2[v][2]]];[[fallthrough]];
        case 2:d&=tab[c[pair1[v][1]]|c[pair2[v][1]]];[[fallthrough]];
        case 1:d&=tab[c[pair1[v][0]]|c[pair2[v][0]]];
    }
    while(d){
        int b=d&-d;d-=b;c[v]=b;
        if(colour(v+1,b==4?15:cap))return true;
    }
    c[v]=0;return false;
}
bool four(){
    memset(c,0,sizeof c);memset(nt,0,sizeof nt);
    for(int v=0;v<n;v++){
        int a=adj[v][0],b=adj[v][1],d=adj[v][2];
        if(!(a<b && b<d))abort();
        int i=nt[d]++;pair1[d][i]=a;pair2[d][i]=b;
    }
    c[0]=1;c[1]=2;
    if(!colour(2,7))return false;
    for(int v=0;v<n;v++){
        const auto *e=adj[v];
        int mask=c[e[0]]|c[e[1]]|c[e[2]];
        if((mask&c[v]) || __builtin_popcount((unsigned)mask)!=2)abort();
    }
    return true;
}
struct Partition{
    int id[MAX];U ne[MAX];
    int choices(int v)const{
        int q[3]={id[adj[v][0]],id[adj[v][1]],id[adj[v][2]]},m=0;
        for(int k=0;k<3;k++){
            int s=q[k],a=q[(k+1)%3],b=q[(k+2)%3];
            if(a!=s && b!=s && !(ne[a]&B(b)))m|=1<<k;
        }
        return m;
    }
    void select(int v,int k){
        int s=id[adj[v][k]],a=id[adj[v][(k+1)%3]],b=id[adj[v][(k+2)%3]];
        if(a!=b){
            ne[a]|=ne[b];
            for(int i=0;i<n;i++){
                if(id[i]==b)id[i]=a;
                if(ne[i]&B(b))ne[i]=(ne[i]^B(b))|B(a);
            }
        }
        ne[a]|=B(s);ne[s]|=B(a);
    }
    bool solve(U todo){
        if(!todo){
            for(int v=0;v<n;v++){
                U m=0;for(int j=0;j<3;j++)m|=B(id[adj[v][j]]);
                if((m&B(id[v]))||__builtin_popcount(m)!=2)abort();
            }
            return true;
        }
        int best=4,p=-1,mask=0;
        for(U t=todo;t;t&=t-1){
            int v=bit(t),m=choices(v),h=__builtin_popcount((unsigned)m);
            if(!h)return false;
            if(h<best){best=h;p=v;mask=m;if(h==1)break;}
        }
        todo^=B(p);
        for(;mask;mask&=mask-1){
            Partition q=*this;q.select(p,bit(mask));
            if(q.solve(todo)){*this=q;return true;}
        }
        return false;
    }
};
void classify(){
    if(hasF()){tot[res][0]++;return;}
    if(four()){tot[res][1]++;return;}
    Partition p={};
    for(int v=0;v<n;v++){p.id[v]=v;p.ne[v]=A[v];}
    if(!p.solve(B(n)-1)){tot[res][2]++;return;}
    tot[res][3]++;
    printf("HIT %d graph6=",res);putchar(n+63);
    int h=0,k=0;for(int v=1;v<n;v++)for(int u=0;u<v;u++){
        h=2*h+bool(A[v]&B(u));if(++k==6){putchar(h+63);h=k=0;}
    }
    if(k)putchar((h<<(6-k))+63);
    printf(" colours=");for(int i=0;i<n;i++)printf("%s%d",i?",":"",p.id[i]);
    puts("");fflush(stdout);
}
void grow(int i,int top);
void advance(int i,int top){
    code[i]=pack(adj[i][0],adj[i][1],adj[i][2]);grow(i+1,top);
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
void descend(int i,int top){
    if(i==n || (i>=4 && (i<=10 || !(i%2)))){
        Relabel r;if(r.noncanon(i,top))return;
    }
    if(i==n)classify();else choices(i,top,3-deg[i],i+1);
}
void grow(int i,int top){
    while(i<top && deg[i]==3){code[i]=pack(adj[i][0],adj[i][1],adj[i][2]);i++;}
    if(i==top && top<n)return;
    if(!active && (i>=10 || i==n)){
        res=prefixes++%modulus;
        if(res<lo || res>=hi)return;
        active=true;descend(i,top);active=false;
    }else descend(i,top);
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    n=atoi(argv[1]);modulus=atoi(argv[2]);lo=atoi(argv[3]);hi=atoi(argv[4]);
    if(n<4||n>30||modulus<1||modulus>1024||lo<0||hi>modulus||lo>=hi)return 2;
    for(int m=0;m<16;m++)tab[m]=__builtin_popcount((unsigned)m)==1?15^m:m;
    for(int k=1;k<=3;k++)linkv(0,k);
    code[0]=pack(1,2,3);grow(1,4);
    for(int i=lo;i<hi;i++)
        printf("S %d %d %lld %lld %lld %lld %lld\n",n,i,prefixes,tot[i][0],tot[i][1],tot[i][2],tot[i][3]);
}
'''
(w/"s.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-march=native",str(w/"s.cpp"),"-o",str(w/"s")],check=True)
def run(n, mod, lo, hi, timeout):
    t = time.monotonic()
    p = subprocess.run([str(w/"s"),str(n),str(mod),str(lo),str(hi)],check=True,
                       capture_output=True,text=True,timeout=timeout)
    rows = []
    for line in p.stdout.splitlines():
        if line.startswith("S "):
            rows.append(tuple(map(int,line.split()[1:])))
        else:
            print(line,flush=True)
    assert [r[:2] for r in rows] == [(n,i) for i in range(lo,hi)]
    return rows, time.monotonic()-t
for n,total,reject in [(14,509,None),(18,41301,None),(20,510489,839)]:
    rows,dt=run(n,1,0,1,75)
    _,_,prefixes,f,yes,no,hit=rows[0]
    print("control",n,"prefixes",prefixes,"FFqbG/four/unrestricted-no/hit",f,yes,no,hit,"seconds",round(dt,2),flush=True)
    assert f+yes+no+hit==total and hit==0
    if reject is not None:
        assert (f,yes,no)==(reject,total-reject,0)

allrows=[]
mod=256
for s in range(mod):
    remaining=278-(time.monotonic()-start)
    if remaining<12 or (allrows and remaining<1.6*max(6,dt)):
        break
    try:
        rows,dt=run(24,mod,s,s+1,remaining)
    except subprocess.TimeoutExpired:
        print("unfinished residue (not counted):",s,flush=True)
        break
    allrows.extend(rows)
    with (w/"manifest.jsonl").open("a") as out:
        print(json.dumps(rows[0]),file=out)
    if s<2 or rows[0][-2:]!=(0,0) or s%8==7:
        print("shard row [n,res,prefixes,FFqbG,four,unrestricted-no,hit]:",rows[0],"seconds",round(dt,2),flush=True)
    if rows[0][-1]:
        break
print("completed residues [0,%d) / %d;"%(len(allrows),mod),
      "FFqbG/four/unrestricted-no/hit",tuple(sum(r[j] for r in allrows) for j in range(3,7)),
      "elapsed",round(time.monotonic()-start,1),flush=True)
```
