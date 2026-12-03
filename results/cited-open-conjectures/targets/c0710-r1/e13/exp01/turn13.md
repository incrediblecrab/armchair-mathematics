```python
from itertools import permutations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess

# Universal cover: choose four rows maximizing the sum of their six
# folded-distance weights. In particular this time distance-one rows
# and cliques of every size are included in the SAME enumeration.
F=2047
wt=[0,4096,512,64,1,8]
def norm(x): return (x^F if x&1 else x)>>1
def dist(x,y):
    d=(x^y).bit_count()
    return min(d,11-d)
def comp(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for r in comp(n-i,k-1): yield (i,)+r

actions=set()
for p in permutations(range(4)):
    for b in range(8):
        actions.add(tuple(b^sum(((((v<<1)>>p[j])^((v<<1)>>p[0]))&1)<<(j-1)
                                for j in (1,2,3)) for v in range(8)))
seen=set()
jobs=[]
for v in comp(11,8):
    if v in seen: continue
    seen.update(tuple(v[j] for j in p) for p in actions)
    cols=[j for j,n in enumerate(v) for _ in range(n)]
    rr=(0,)+tuple(norm(sum(((t>>i)&1)<<j for j,t in enumerate(cols))) for i in range(3))
    if len(set(rr))!=4: continue
    score=sum(wt[dist(x,y)] for i,x in enumerate(rr) for y in rr[:i])
    jobs.append((score,rr,v))
jobs.sort(reverse=True)
assert len(seen)==31824 and len(actions)==192
print("distinct-row quartet orbits:",len(jobs),flush=True)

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
E edge[1024]; B base,inc[1024];
Set adj[1024];int row[13],w[1024],delta[13][1024],bound[13][13][13],word[1024];
int lev,target,win;long long nodes,tests;bool timed;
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
    int j=0,wt[]={0,4096,512,64,1,8};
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
void push(int x){
    int l=lev++;row[l]=x;
    for(int y=0;y<1024;y++)delta[l][y]=w[x^y];
    for(int i=0;i<l;i++)for(int j=0;j<i;j++)
        bound[l][i][j]=target-delta[l][row[i]]-delta[l][row[j]]-delta[i][row[j]];
}
bool ranks(int x,int lo){
    for(int i=max(2,lo);i<lev;i++){
        int a=delta[i][x];
        for(int j=1;j<i;j++){
            int b=a+delta[j][x];
            for(int k=0;k<j;k++)if(b+delta[k][x]>bound[i][j][k])return false;
        }
    }return true;
}
int light(int x){int v=x<<1;return __builtin_popcount((unsigned)v)<=5?v:(v^2047);}
bool first(int x){
    int v=light(x),occupied[8]{};
    for(int j=0;j<11;j++){
        int h=0;
        for(int i=1;i<4;i++)h=h*2+(((row[i]<<1)>>j)&1);
        if(v&(1<<j)){if(occupied[h])return false;}else occupied[h]=1;
    }return true;
}
bool extend(B &s,int x){
    merge(s,inc[x]);for(int i=4;i<lev;i++)add(s,edge[row[i]^x]);tests++;
    return valid(s);
}
void search(const B &s,Set cand){
    if(timed||win)return;
    if((++nodes&255)==0 && chrono::steady_clock::now()>=deadline){timed=true;return;}
    int n=0,need=13-lev;
    for(int j=0;j<16;j++){
        U z=cand[j];
        while(z){
            int h=__builtin_ctzll(z),x=word[64*j+h];U bit=U(1)<<h;z-=bit;
            B t=s;
            if(!extend(t,x)||(lev>4&&!ranks(x,lev-1))){cand[j]-=bit;continue;}
            if(need==1){row[12]=x;win=1;return;}n++;
        }
    }
    if(n<need)return;
    for(int j=0;j<16;j++)while(cand[j]){
        if(n--<need||timed||win)return;
        int idx=64*j+__builtin_ctzll(cand[j]),x=word[idx];cand[j]&=cand[j]-1;
        if(lev==4&&!first(x))continue;
        Set next{};int cnt=0;
        for(int k=j;k<16;k++){next[k]=cand[k]&adj[idx][k];cnt+=__builtin_popcountll(next[k]);}
        if(cnt<need-1)continue;
        B t=s;extend(t,x);push(x);search(t,next);lev--;
    }
}
void job(int id,int ms){
    B b=base;for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(b,edge[row[i]^row[j]]);
    if(!valid(b)){printf("J %d I 0 0\n",id);return;}
    vector<pair<array<int,2>,int>> order;
    for(int x=0;x<1024;x++){
        int su=0;bool old=false;
        for(int i=0;i<4;i++){su+=delta[i][x];old|=x==row[i];}
        if(old||!ranks(x,0))continue;
        inc[x]=B{};for(int i=0;i<4;i++)add(inc[x],edge[x^row[i]]);
        B t=b;merge(t,inc[x]);if(valid(t))order.push_back({{-su,light(x)},x});
    }
    sort(order.begin(),order.end());
    int n=order.size();Set cand{};
    for(int i=0;i<n;i++){word[i]=order[i].second;adj[i]=Set{};cand[i/64]|=U(1)<<(i%64);}
    for(int i=0;i<n;i++){
        int x=word[i];B t=b;merge(t,inc[x]);push(x);
        for(int j=0;j<i;j++){
            int y=word[j];if(!ranks(y,4))continue;
            B u=t;merge(u,inc[y]);add(u,edge[x^y]);if(!valid(u))continue;
            adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);
        }lev--;
    }
    nodes=tests=0;timed=false;
    deadline=chrono::steady_clock::now()+chrono::milliseconds(ms);
    search(b,cand);
    printf("J %d %c %lld %lld\n",id,win?'W':timed?'T':'E',nodes,tests);
}
int main(){
    setup();int id,ms,x;
    while(scanf("%d%d%d",&id,&target,&ms)==3){
        lev=0;for(int i=0;i<4;i++){if(scanf("%d",&x)!=1)return 2;push(x);}
        job(id,ms);if(win)break;
    }
    if(win){printf("ROWS");for(int x:row)printf(" %d",x<<1);printf("\n");}
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-march=native","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    def run(ids,ms):
        data="\n".join(" ".join(map(str,(i,jobs[i][0],ms,*jobs[i][1]))) for i in ids)
        out=subprocess.check_output([str(p/"s")],input=data+"\n",text=True,timeout=245)
        rec=[l.split() for l in out.splitlines() if l.startswith("J ")]
        for l in out.splitlines():
            if l.startswith("ROWS "):
                rows=list(map(int,l.split()[1:]))
                hist=Counter()
                for s in range(0,2048,2):
                    def coll(t):
                        b=Counter(min(x&t,(~x)&t) for x in rows)
                        return sum(v*(v-1)//2 for v in b.values())
                    hist[min(coll(s),coll(F^s))]+=1
                print("WITNESS",rows,sorted(hist.items()))
                assert max(hist)<=1
        print("jobs",len(rec),"status",sorted(Counter(z[2] for z in rec).items()),
              "nodes",sum(int(z[3]) for z in rec),"tests",sum(int(z[4]) for z in rec),flush=True)
        return [int(z[1]) for z in rec if z[2]=='T'],any(z[2]=='W' for z in rec)
    from time import monotonic
    start=monotonic()
    rem,win=run(range(len(jobs)),350)
    if rem and not win:
        ms=max(200,int((230-(monotonic()-start))*1000/len(rem)))
        rem,win=run(rem,ms)
    print("unfinished (id,score,normalized quartet):",[(i,*jobs[i][:2]) for i in rem])
```
