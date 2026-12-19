```python
from itertools import permutations
from collections import Counter, defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

F = 2047
wt = (0,1,512,64,8,4096)
def norm(x): return (x ^ F if x & 1 else x) >> 1
def light(x): return x if x.bit_count() <= 5 else F ^ x
def dist(x,y):
    d = (x ^ y).bit_count()
    return min(d,11-d)
def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in comp(n-i,k-1): yield (i,)+r

actions=set()
for pi in permutations(range(4)):
    for flip in range(8):
        actions.add(tuple(flip ^ sum(((((v<<1)>>pi[j])^((v<<1)>>pi[0]))&1)<<(j-1)
                                     for j in (1,2,3)) for v in range(8)))
seen=set()
jobs=[]
for v in comp(11,8):
    if v in seen: continue
    seen.update(tuple(v[j] for j in p) for p in actions)
    cols=[j for j,n in enumerate(v) for _ in range(n)]
    rr=(0,)+tuple(norm(sum(((t>>i)&1)<<j for j,t in enumerate(cols))) for i in range(3))
    ds=[dist(x,y) for i,x in enumerate(rr) for y in rr[:i]]
    if min(ds)>=2 and ds.count(5)==5:
        jobs.append((sum(wt[d] for d in ds),rr,v))
jobs.sort(reverse=True)
assert len(jobs)==7

def signature(rr):
    s=defaultdict(list)
    for j in range(11):
        s[tuple((x>>j)&1 for x in rr)].append(j)
    return s

def minima(rr):
    # Return all orbit minima under explicit isometries of this quartet.
    phys=[x<<1 for x in rr]
    src=signature([light(x) for x in phys[1:]])
    gens=set()
    for js in src.values():
        for i,j in zip(js,js[1:]):
            pm=list(range(11)); pm[i],pm[j]=pm[j],pm[i]
            gens.add((tuple(pm),0))
    for targets in permutations(phys):
        t=targets[0]
        dst=signature([light(x^t) for x in targets[1:]])
        if {v:len(z) for v,z in src.items()} != {v:len(z) for v,z in dst.items()}:
            continue
        pm=list(range(11))
        for v,z in src.items():
            for i,j in zip(z,dst[v]): pm[i]=j
        gens.add((tuple(pm),t))
    ds=list(range(1024))
    def root(x):
        while ds[x]!=x:
            ds[x]=ds[ds[x]]; x=ds[x]
        return x
    for pm,t in gens:
        trans=[0]*1024
        for x in range(1,1024):
            bit=x&-x
            trans[x]=trans[x-bit]^(1<<pm[bit.bit_length()])
        fun=[norm(y^t) for y in trans]
        assert set(map(fun.__getitem__,rr))==set(rr)
        for x,y in enumerate(fun):
            a,b=root(x),root(y)
            if a!=b: ds[max(a,b)]=min(a,b)
    return [int(root(x)==x) for x in range(1024)]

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
E edge[1024]; B base,inc4[1024],inc5[1024];Set adj[1024];
int row[13],w[1024],ds[13][1024],tri[13][13][13],word[1024],rep[1024];
int target,attach,lev,win;
struct Triple{int i,j,k;};
vector<Triple> equal4[13];
long long nodes,tests,started,finished;
bool timed;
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
        int i=j/64,t=s^2047;U bit=U(1)<<(j%64);
        if(h==4)base.b[i]|=bit;
        for(int x=0;x<1024;x++){
            int v=x<<1;
            if((v&s)==0 || (v&s)==s)edge[x].a[i]|=bit;
            if((v&t)==0 || (v&t)==t)edge[x].c[i]|=bit;
        }j++;
    }
}
bool push(int x){
    int l=lev;row[l]=x;equal4[l].clear();
    for(int y=0;y<1024;y++)ds[l][y]=w[x^y];
    for(int i=0;i<l;i++)for(int j=0;j<i;j++){
        tri[l][i][j]=target-ds[l][row[i]]-ds[l][row[j]]-ds[i][row[j]];
        for(int k=0;k<j;k++){
            if(ds[k][x]+ds[j][x]+ds[i][x]!=tri[i][j][k])continue;
            equal4[l].push_back({i,j,k});
            if(l>=4)for(int e=0;e<l;e++)if(e!=i && e!=j && e!=k){
                int y=row[e];
                if(ds[l][y]+ds[i][y]+ds[j][y]+ds[k][y]>attach)return false;
            }
        }
    }
    lev++;return true;
}
bool ranks(int x,int lo,bool fifth){
    for(int i=max(2,lo);i<lev;i++){
        int a=ds[i][x];
        for(int j=1;j<i;j++){
            int b=a+ds[j][x];
            for(int k=0;k<j;k++)if(b+ds[k][x]>tri[i][j][k])return false;
        }
        if(fifth)for(auto t:equal4[i])
            if(a+ds[t.i][x]+ds[t.j][x]+ds[t.k][x]>attach)return false;
    }
    return true;
}
int light(int x){int v=x<<1;return __builtin_popcount((unsigned)v)<=5?v:(v^2047);}
bool first6(int x){
    int v=light(x),occupied[16]{};
    for(int j=0;j<11;j++){
        int h=0;
        for(int i=1;i<=4;i++)h=h*2+(((row[i]<<1)>>j)&1);
        if(v&(1<<j)){if(occupied[h])return false;}else occupied[h]=1;
    }return true;
}
bool extend(B &s,int x){
    merge(s,inc5[x]);for(int i=5;i<lev;i++)add(s,edge[row[i]^x]);tests++;
    return valid(s);
}
void search(const B &s,Set cand){
    if(timed||win)return;
    if((++nodes&1023)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    int n=0,need=13-lev;
    for(int j=0;j<16;j++){
        U z=cand[j];
        while(z){
            int h=__builtin_ctzll(z),x=word[64*j+h];U bit=U(1)<<h;z-=bit;
            B t=s;
            if(!extend(t,x)||(lev>5&&!ranks(x,lev-1,true))){cand[j]-=bit;continue;}
            if(need==1){row[12]=x;win=1;return;}n++;
        }
    }
    if(n<need)return;
    for(int j=0;j<16;j++)while(cand[j]){
        if(n--<need||timed||win)return;
        int idx=64*j+__builtin_ctzll(cand[j]),x=word[idx];cand[j]&=cand[j]-1;
        if(lev==5&&!first6(x))continue;
        Set next{};int cnt=0;
        for(int k=j;k<16;k++){next[k]=cand[k]&adj[idx][k];cnt+=__builtin_popcountll(next[k]);}
        if(cnt<need-1)continue;
        B t=s;extend(t,x);if(!push(x))continue;search(t,next);lev--;
    }
}
void job(int id,int ms){
    B b=base;for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(b,edge[row[i]^row[j]]);
    if(!valid(b)){printf("INVALID %d\n",id);return;}
    vector<int> allowed;
    int su[1024]{};
    for(int x=0;x<1024;x++){
        int mi=99999;
        for(int i=0;i<4;i++){su[x]+=ds[i][x];mi=min(mi,ds[i][x]);}
        if(mi<=1||!ranks(x,0,false))continue;
        inc4[x]=B{};for(int i=0;i<4;i++)add(inc4[x],edge[x^row[i]]);
        B t=b;merge(t,inc4[x]);if(valid(t))allowed.push_back(x);
    }
    vector<int> roots;
    for(int x:allowed)if(rep[x])roots.push_back(x);
    sort(roots.begin(),roots.end(),[&](int a,int b){return su[a]!=su[b]?su[a]>su[b]:a<b;});
    deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    nodes=tests=started=finished=0;timed=false;
    for(int z:roots){
        if(chrono::steady_clock::now()>=deadline){timed=true;break;}
        started++;attach=su[z];if(!push(z)){finished++;continue;}
        B bz=b;merge(bz,inc4[z]);
        vector<pair<array<int,2>,int>> order;
        for(int x:allowed){
            if(w[z^x]<=1 || su[x]>attach || !ranks(x,2,true))continue;
            inc5[x]=inc4[x];add(inc5[x],edge[x^z]);
            B t=bz;merge(t,inc5[x]);if(valid(t))order.push_back({{-su[x]-w[z^x],light(x)},x});
        }
        sort(order.begin(),order.end());
        int n=order.size();Set cand{};
        for(int i=0;i<n;i++){word[i]=order[i].second;adj[i]=Set{};cand[i/64]|=U(1)<<(i%64);}
        for(int i=0;i<n;i++){
            int x=word[i];B t=bz;merge(t,inc5[x]);
            if(!push(x))continue;
            for(int j=0;j<i;j++){
                int y=word[j];if(w[x^y]<=1||!ranks(y,5,true))continue;
                B u=t;merge(u,inc5[y]);add(u,edge[x^y]);if(!valid(u))continue;
                adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);
            }lev--;
        }
        search(bz,cand);lev--;if(win||timed)break;finished++;
    }
    printf("shape %d score %d candidates %zu fifth_orbits %zu started %lld finished %lld nodes %lld tests %lld %s\n",
           id,target,allowed.size(),roots.size(),started,finished,nodes,tests,win?"WITNESS":timed?"cutoff":"exhausted");
    fflush(stdout);
}
int main(){
    setup();int id,ms,x;
    while(scanf("%d%d%d",&id,&target,&ms)==3){
        lev=0;for(int i=0;i<4;i++){if(scanf("%d",&x)!=1 || !push(x))return 2;}
        for(int &v:rep)if(scanf("%d",&v)!=1)return 2;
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
        data=[]
        for i,secs in [(2,42),(3,42),(4,53),(5,47),(6,52)]:
            s,r,_=jobs[i]
            data.append(" ".join(map(str,(i,s,1000*secs,*r,*minima(r)))))
        out=subprocess.check_output([str(p/"s")],input="\n".join(data)+"\n",text=True,timeout=255)
    print(out,end="")
    for line in out.splitlines():
        if line.startswith("ROWS "):
            rows=list(map(int,line.split()[1:]))
            hist=Counter()
            for s in range(0,2048,2):
                def collisions(t):
                    b=Counter(min(x&t,(~x)&t) for x in rows)
                    return sum(v*(v-1)//2 for v in b.values())
                hist[min(collisions(s),collisions(F^s))]+=1
            assert len(set(rows))==len(rows)==13 and max(hist)<=1
            print("Independent sign-witness histogram:",sorted(hist.items()))
else:
    print("No compiler; residual four-shape branches not run.")
```
