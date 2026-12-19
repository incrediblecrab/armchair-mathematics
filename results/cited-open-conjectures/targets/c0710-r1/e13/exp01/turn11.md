```python
from itertools import permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Choose four anchor rows maximizing an additive score over their six
# pair distances. The base-eight digits, in priority order, count
# distances 5,2,3,4,1. No four rows of a completion may score higher.
# This includes triangle-free and even orthogonal-edge-free matrices.
F = 2047
wt = [0,1,512,64,8,4096]
def norm(x): return (x ^ F if x & 1 else x) >> 1
def dist(x,y):
    t = (x ^ y).bit_count()
    return min(t,11-t)
def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for v in comp(n-i,k-1): yield (i,)+v

# Column signatures of four rows after orienting each column by row 0.
# Reordering rows and independently negating rows induces 192 actions
# on the eight signatures. Column permutations preserve just the counts.
actions=set()
for pi in permutations(range(4)):
    for flip in range(8):
        p=[]
        for v in range(8):
            w=v<<1
            q=sum((((w>>pi[j])^(w>>pi[0]))&1)<<(j-1) for j in (1,2,3))
            p.append(q^flip)
        actions.add(tuple(p))
assert len(actions)==192
seen=set()
jobs=[]
for v in comp(11,8):
    if v in seen: continue
    seen.update(tuple(v[j] for j in p) for p in actions)
    cols=[j for j,n in enumerate(v) for _ in range(n)]
    rr=[0]+[norm(sum(((t>>i)&1)<<j for j,t in enumerate(cols))) for i in range(3)]
    if len(set(rr))!=4: continue
    ds=[dist(rr[i],rr[j]) for i in range(4) for j in range(i)]
    # Distance one has separately been exhausted. A four-clique has
    # already been exhausted by the previous unrestricted clique jobs.
    if min(ds)==1 or ds.count(5)==6: continue
    sums=sum(wt[d] for d in ds)
    jobs.append((sums,tuple(rr),v))
jobs.sort(reverse=True)
print("four-row shapes by number of orthogonal edges before collision pruning:",
      sorted(Counter(s//4096 for s,r,v in jobs).items()),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U=uint64_t;
struct E{U a[13]{},c[13]{};};
struct B{U a[13]{},b[13]{},c[13]{},d[13]{};};
using Set=array<U,16>;
E edge[1024];B base,inc[1024];Set adj[1024];
int row[13],w[1024],scoreLimit,pos[1024],word[1024];
int tri[13][13][13],ds[13][1024],lev,win;
long long visits,tests;
bool cutoff;
chrono::steady_clock::time_point deadline;

inline void add(B &s,const E &e){
    for(int i=0;i<13;i++){
        s.b[i]|=s.a[i]&e.a[i];s.a[i]|=e.a[i];
        s.d[i]|=s.c[i]&e.c[i];s.c[i]|=e.c[i];
    }
}
inline void merge(B &s,const B &t){
    for(int i=0;i<13;i++){
        s.b[i]|=t.b[i]|(s.a[i]&t.a[i]);s.a[i]|=t.a[i];
        s.d[i]|=t.d[i]|(s.c[i]&t.c[i]);s.c[i]|=t.c[i];
    }
}
inline bool valid(const B &s){
    U u=0;for(int i=0;i<13;i++)u|=s.b[i]&s.d[i];return !u;
}
void setup(){
    int j=0,wt[]={0,1,512,64,8,4096};
    for(int x=0;x<1024;x++){
        int d=__builtin_popcount((unsigned)x);w[x]=wt[min(d,11-d)];
    }
    for(int s=0;s<2048;s++){
        int h=__builtin_popcount((unsigned)s);if(h!=4&&h!=5)continue;
        U bit=U(1)<<(j%64);int i=j/64,t=s^2047;
        if(h==4)base.b[i]|=bit;
        for(int x=0;x<1024;x++){
            int v=x<<1;
            if((v&s)==0 || (v&s)==s)edge[x].a[i]|=bit;
            if((v&t)==0 || (v&t)==t)edge[x].c[i]|=bit;
        }j++;
    }
}
void push(int x){
    int l=lev;row[l]=x;
    for(int i=0;i<l;i++)for(int j=0;j<i;j++)
        tri[l][i][j]=scoreLimit-w[x^row[i]]-w[x^row[j]]-w[row[i]^row[j]];
    for(int y=0;y<1024;y++)ds[l][y]=w[x^y];
    lev++;
}
bool ranks(int x,int lo){
    // Triples whose last index precedes lo were tested in the parent.
    for(int i=max(2,lo);i<lev;i++){
        int a=ds[i][x];if(a==1)return false;
        for(int j=1;j<i;j++){
            int b=a+ds[j][x];
            for(int k=0;k<j;k++)if(b+ds[k][x]>tri[i][j][k])return false;
        }
    }return true;
}
bool extend(B &s,int x){
    merge(s,inc[x]);for(int i=4;i<lev;i++)add(s,edge[row[i]^x]);tests++;
    return valid(s);
}
int light(int x){
    int v=x<<1;
    return __builtin_popcount((unsigned)v)<=5?v:(v^2047);
}
bool orbitfirst(int x){
    // Permute equal-signature columns of the anchor to put the ones
    // of the light representative at the least available positions.
    int v=light(x),occupied[16]{};
    for(int j=0;j<11;j++){
        int h=0;
        for(int i=1;i<4;i++)h=h*2+(((row[i]<<1)>>j)&1);
        if(v&(1<<j)){if(occupied[h])return false;}
        else occupied[h]=1;
    }return true;
}
void search(const B &s,Set cand){
    if(cutoff || win)return;
    if((++visits&511)==0 && chrono::steady_clock::now()>=deadline){cutoff=true;return;}
    int n=0,need=13-lev;
    for(int j=0;j<16;j++){
        U z=cand[j];
        while(z){
            int h=__builtin_ctzll(z),x=word[64*j+h];U bit=U(1)<<h;z-=bit;
            B t=s;
            if(!extend(t,x)||(lev>4 && !ranks(x,lev-1))){cand[j]-=bit;continue;}
            if(need==1){row[12]=x;win=1;return;}n++;
        }
    }
    if(n<need)return;
    for(int j=0;j<16;j++)while(cand[j]){
        if(n--<need||cutoff||win)return;
        int idx=64*j+__builtin_ctzll(cand[j]),x=word[idx];cand[j]&=cand[j]-1;
        if(lev==4&&!orbitfirst(x))continue;
        Set next{};int cnt=0;
        for(int k=j;k<16;k++){next[k]=cand[k]&adj[idx][k];cnt+=__builtin_popcountll(next[k]);}
        if(cnt<need-1)continue;
        B t=s;extend(t,x);push(x);search(t,next);lev--;
    }
}
void job(int id,int ms){
    B b=base;for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(b,edge[row[i]^row[j]]);
    if(!valid(b)){printf("J %d %d invalid 0 0 0\n",id,scoreLimit);return;}
    vector<pair<array<int,3>,int>> order;
    for(int x=0;x<1024;x++){
        int mi=99999,su=0;
        for(int i=0;i<4;i++){mi=min(mi,ds[i][x]);su+=ds[i][x];}
        if(mi<=1||!ranks(x,0))continue;
        inc[x]=B{};for(int i=0;i<4;i++)add(inc[x],edge[x^row[i]]);
        B t=b;merge(t,inc[x]);if(valid(t))order.push_back({{-su,mi,light(x)},x});
    }
    sort(order.begin(),order.end());
    int n=order.size();Set cand{};
    for(int i=0;i<n;i++){word[i]=order[i].second;adj[i]=Set{};cand[i/64]|=U(1)<<(i%64);}
    for(int i=0;i<n;i++){
        int x=word[i];B t=b;merge(t,inc[x]);push(x);
        for(int j=0;j<i;j++){
            int y=word[j];if(ds[4][y]<=1||!ranks(y,4))continue;
            B u=t;merge(u,inc[y]);add(u,edge[x^y]);if(!valid(u))continue;
            adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);
        }lev--;
    }
    deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    visits=tests=0;cutoff=false;
    search(b,cand);
    printf("J %d %d %s %d %lld %lld\n",id,scoreLimit,win?"WITNESS":cutoff?"cutoff":"exhausted",n,visits,tests);
}
int main(){
    setup();int id,ms,x;
    while(scanf("%d%d%d",&id,&scoreLimit,&ms)==3){
        lev=0;for(int i=0;i<4;i++){if(scanf("%d",&x)!=1)return 2;push(x);}
        job(id,ms);if(win)break;
    }
    if(win){printf("ROWS");for(int x:row)printf(" %d",x<<1);printf("\n");}
}
'''
cc=next((shutil.which(x) for x in ("g++","clang++","c++") if shutil.which(x)),None)
if cc:
    with TemporaryDirectory() as td:
        p=Path(td)
        (p/"s.cpp").write_text(src)
        subprocess.run([cc,"-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
        budget=222000
        # Probe each shape; allocate more time to likely dense search trees.
        weights=[2 if s//4096>=3 else 1 for s,r,v in jobs]
        data="\n".join(" ".join(map(str,(i,s,budget*weights[i]//sum(weights),*r)))
                       for i,(s,r,v) in enumerate(jobs))
        out=subprocess.check_output([str(p/"s")],input=data+"\n",text=True,timeout=265)
    rec=[line.split() for line in out.splitlines() if line.startswith("J ")]
    print("by best four-row orthogonal-edge count and status:",
          sorted(Counter((int(z[2])//4096,z[3]) for z in rec).items()))
    print("unfinished shape id, score, candidates, nodes:",
          [(int(z[1]),int(z[2]),int(z[4]),int(z[5])) for z in rec if z[3]=='cutoff'])
    print("total nodes, extension tests:",sum(int(z[5]) for z in rec),sum(int(z[6]) for z in rec))
    for line in out.splitlines():
        if line.startswith("ROWS "):
            rows=list(map(int,line.split()[1:]))
            hist=Counter()
            for s in range(0,2048,2):
                def collisions(t):
                    b=Counter(min(x&t,(~x)&t) for x in rows)
                    return sum(v*(v-1)//2 for v in b.values())
                hist[min(collisions(s),collisions(F^s))]+=1
            print("SIGN WITNESS:",rows,"independent histogram",sorted(hist.items()))
            assert len(set(rows))==len(rows)==13 and max(hist)<=1
else:
    print("No native compiler; four-row branches not run.")
```
