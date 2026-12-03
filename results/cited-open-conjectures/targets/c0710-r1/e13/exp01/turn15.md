```python
from pathlib import Path
from tempfile import mkdtemp
from itertools import permutations
from collections import Counter
import subprocess, hashlib, time

# A replayable refutation forest, not just search counts. Each proof node
# supplies a cutoff, a coloring, or a split. The checker reads the proof
# rather than trusting the generator's conclusion, and checks EOF.
p = Path(mkdtemp(prefix="sign11-cert-", dir=".")).resolve()
print("certificate workspace:", p.name, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using U=uint64_t;
using Set=array<U,16>;
struct E{U a[13]{},c[13]{};};
struct B{U a[13]{},b[13]{},c[13]{},d[13]{};};
E edge[1024]; B base,inc[1024]; Set adj[1024];
int row[13],weight[1024][1024],*ds[13],tri[13][13][13],word[1024];
int lev,target,NW,anchor,attach,rep[1024]; bool strong;
struct T{int i,j,k;};
vector<T> tied[13];
FILE *tape;
bool checking;
long long counts[3]{};
void require(bool b){if(!b){fprintf(stderr,"invalid proof or uncovered model\n");exit(2);}}
int pc(U x){return __builtin_popcountll(x);}
int take(U &x){int j=__builtin_ctzll(x);x&=x-1;return j;}
void add(B &s,const E &e){
    for(int i=0;i<13;i++){
        s.b[i]|=s.a[i]&e.a[i];s.a[i]|=e.a[i];
        s.d[i]|=s.c[i]&e.c[i];s.c[i]|=e.c[i];
    }
}
void merge(B &s,const B &t){
    for(int i=0;i<13;i++){
        s.b[i]|=t.b[i]|(s.a[i]&t.a[i]);s.a[i]|=t.a[i];
        s.d[i]|=t.d[i]|(s.c[i]&t.c[i]);s.c[i]|=t.c[i];
    }
}
bool valid(const B &s){
    U u=0;for(int i=0;i<13;i++)u|=s.b[i]&s.d[i];return !u;
}
void setup(){
    int j=0,wt[]={0,4096,512,64,1,8};
    for(int x=0;x<1024;x++)for(int y=0;y<1024;y++){
        int d=pc(x^y);weight[x][y]=wt[min(d,11-d)];
    }
    for(int s=0;s<2048;s++)if(pc(s)==4||pc(s)==5){
        int i=j/64,t=s^2047;U bit=U(1)<<(j%64);
        if(pc(s)==4)base.b[i]|=bit;
        for(int x=0;x<1024;x++){
            int v=x<<1;
            if((v&s)==0 || (v&s)==s)edge[x].a[i]|=bit;
            if((v&t)==0 || (v&t)==t)edge[x].c[i]|=bit;
        }j++;
    }
    require(j==792);
}
int light(int x){int v=x<<1;return pc(v)<=5?v:(v^2047);}
bool leader(int x){
    // Within each column-signature block, ones in the unique light
    // representative precede zeros. This minimizes its integer value.
    int v=light(x),occupied[16]{};
    for(int j=0;j<11;j++){
        int h=0;
        for(int i=1;i<anchor;i++)h=h*2+(((row[i]<<1)>>j)&1);
        if(v&(1<<j)){if(occupied[h])return false;}else occupied[h]=1;
    }return true;
}
bool push(int x){
    int l=lev;row[l]=x;ds[l]=weight[x];tied[l].clear();
    for(int i=0;i<l;i++)for(int j=0;j<i;j++){
        tri[l][i][j]=target-ds[l][row[i]]-ds[l][row[j]]-ds[i][row[j]];
        if(strong)for(int k=0;k<j;k++){
            if(ds[k][x]+ds[j][x]+ds[i][x]!=tri[i][j][k])continue;
            tied[l].push_back({i,j,k});
            if(l>=4)for(int e=0;e<l;e++)if(e!=i && e!=j && e!=k){
                int y=row[e];
                if(ds[l][y]+ds[i][y]+ds[j][y]+ds[k][y]>attach)return false;
            }
        }
    }
    lev++;return true;
}
bool ranks(int x,int lo){
    for(int i=max(2,lo);i<lev;i++){
        int a=ds[i][x];
        for(int j=1;j<i;j++){
            int b=a+ds[j][x];
            for(int k=0;k<j;k++)if(b+ds[k][x]>tri[i][j][k])return false;
        }
        if(strong)for(auto t:tied[i])
            if(a+ds[t.i][x]+ds[t.j][x]+ds[t.k][x]>attach)return false;
    }
    return true;
}
bool extend(B &s,int x){
    merge(s,inc[x]);for(int i=anchor;i<lev;i++)add(s,edge[row[i]^x]);return valid(s);
}
int filter(const B &s,Set &cand){
    int n=0;
    for(int i=0;i<NW;i++){
        U live=cand[i],w=live;
        while(w){
            int h=take(w),x=word[64*i+h];B t=s;
            if(!extend(t,x)||(lev>anchor&&!ranks(x,lev-1)))live^=U(1)<<h;
        }
        cand[i]=live;n+=pc(live);
    }
    return n;
}
int avail(Set &s,int idx,const Set &cand){
    int n=0;for(int j=0;j<NW;j++){s[j]=cand[j]&adj[idx][j];n+=pc(s[j]);}return n;
}
bool color(Set rem,int need){
    // Reconstruct independent color classes, checking each by excluding
    // neighbors whenever a vertex is colored. Success covers EVERY vertex.
    for(int c=1;c<need;c++){
        Set free=rem;
        for(int j=0;j<NW;j++)while(free[j]){
            int k=take(free[j]),idx=64*j+k;rem[j]^=U(1)<<k;
            for(int z=j;z<NW;z++)free[z]&=~adj[idx][z];
        }
        U any=0;for(int j=0;j<NW;j++)any|=rem[j];if(!any)return true;
    }return false;
}
void tree(const B &s,Set cand){
    int n=filter(s,cand),need=13-lev;
    int op;
    if(checking)op=getc(tape);
    else{
        op=n<need?0:(n<125&&need>=3&&color(cand,need)?1:2);
        require(putc(op,tape)!=EOF);
    }
    require(op>=0&&op<=2);counts[op]++;
    if(op==0){require(n<need);return;}
    if(op==1){if(checking)require(color(cand,need));return;}
    require(need>1 || !n);
    for(int j=0;j<NW;j++)while(cand[j]){
        if(n--<need)return;
        int idx=64*j+take(cand[j]),x=word[idx];
        if(lev==anchor&&!leader(x))continue;
        Set next{};if(avail(next,idx,cand)<need-1)continue;
        B t=s;require(extend(t,x));if(!push(x))continue;
        tree(t,next);lev--;
    }
}
void anchored(B b){
    vector<pair<array<int,2>,int>> order;
    for(int x=0;x<1024;x++){
        int su=0;bool old=false;
        for(int i=0;i<lev;i++){su+=ds[i][x];old|=x==row[i];}
        if(old||!ranks(x,0))continue;
        inc[x]=B{};for(int i=0;i<lev;i++)add(inc[x],edge[x^row[i]]);
        B t=b;merge(t,inc[x]);if(valid(t))order.push_back({{-su,light(x)},x});
    }
    sort(order.begin(),order.end());
    int n=order.size();Set cand{};NW=(n+63)/64;
    for(int i=0;i<n;i++){word[i]=order[i].second;adj[i]=Set{};cand[i/64]|=U(1)<<(i%64);}
    for(int i=0;i<n;i++){
        int x=word[i];B t=b;merge(t,inc[x]);if(!push(x))continue;
        for(int j=0;j<i;j++){
            int y=word[j];if(!ranks(y,anchor))continue;
            B u=t;merge(u,inc[y]);add(u,edge[x^y]);if(!valid(u))continue;
            adj[i][j/64]|=U(1)<<(j%64);adj[j][i/64]|=U(1)<<(i%64);
        }lev--;
    }
    tree(b,cand);
}
int main(int ac,char**av){
    require(ac==3);checking=av[1][0]=='v';tape=fopen(av[2],checking?"rb":"wb");require(tape);
    setup();int id,x,mode;
    while(scanf("%d%d%d",&id,&target,&mode)==3){
        lev=0;strong=mode;anchor=4+mode;
        for(int i=0;i<4;i++){require(scanf("%d",&x)==1);require(push(x));}
        B b=base;for(int i=0;i<4;i++)for(int j=0;j<i;j++)add(b,edge[row[i]^row[j]]);
        if(strong)for(int &v:rep)require(scanf("%d",&v)==1);
        if(!valid(b))continue;
        if(!strong)anchored(b);
        else for(int z=0;z<1024;z++)if(rep[z]){
            bool old=false;attach=0;B bz=b;
            for(int i=0;i<4;i++){old|=z==row[i];attach+=weight[z][row[i]];add(bz,edge[z^row[i]]);}
            if(old||!valid(bz)||!ranks(z,0)||!push(z))continue;
            anchored(bz);lev--;
        }
    }
    if(checking)require(getc(tape)==EOF && !ferror(tape));require(fclose(tape)==0);
    printf("%lld %lld %lld\n",counts[0],counts[1],counts[2]);
}
'''
(p/"cert.cpp").write_text(src)
subprocess.run(["c++","-O3","-march=native","-std=c++17",str(p/"cert.cpp"),"-o",str(p/"cert")],check=True)
F=2047
wt=[0,4096,512,64,1,8]
def norm(x): return (x^F if x&1 else x)>>1
def dist(x,y):
    d=(x^y).bit_count()
    return min(d,11-d)
def comp(n,k):
    if k==1: yield (n,)
    else:
        for i in range(n+1):
            for r in comp(n-i,k-1): yield (i,)+r
acts={tuple(b^sum(((((v<<1)>>pi[j])^((v<<1)>>pi[0]))&1)<<(j-1)
                     for j in (1,2,3)) for v in range(8))
      for pi in permutations(range(4)) for b in range(8)}
seen=set()
jobs=[]
for v in comp(11,8):
    if v in seen: continue
    seen.update(tuple(v[j] for j in a) for a in acts)
    cols=[j for j,n in enumerate(v) for _ in range(n)]
    r=(0,)+tuple(norm(sum(((t>>i)&1)<<j for j,t in enumerate(cols))) for i in range(3))
    if len(set(r))==4:
        jobs.append((sum(wt[dist(x,y)] for i,x in enumerate(r) for y in r[:i]),r,v))
jobs.sort(reverse=True)
hard={197,202,221,243,244}
from collections import defaultdict
def minima(rr):
    def light(x): return x if x.bit_count()<=5 else F^x
    def sig(rows):
        out=defaultdict(list)
        for j in range(11):out[tuple((x>>j)&1 for x in rows)].append(j)
        return out
    phys=[x<<1 for x in rr]
    src=sig([light(x) for x in phys[1:]])
    gs=set()
    for js in src.values():
        for i,j in zip(js,js[1:]):
            pm=list(range(11));pm[i],pm[j]=pm[j],pm[i]
            gs.add((tuple(pm),0))
    for ts in permutations(phys):
        t=ts[0];dst=sig([light(x^t) for x in ts[1:]])
        if {v:len(z) for v,z in src.items()}!={v:len(z) for v,z in dst.items()}:continue
        pm=list(range(11))
        for v,js in src.items():
            for i,j in zip(js,dst[v]):pm[i]=j
        gs.add((tuple(pm),t))
    pa=list(range(1024))
    def root(x):
        while pa[x]!=x:pa[x]=pa[pa[x]];x=pa[x]
        return x
    for pm,t in gs:
        mp=[norm(t^sum(((x<<1>>j)&1)<<pm[j] for j in range(11))) for x in range(1024)]
        assert {mp[x] for x in rr}==set(rr) and len(set(mp))==1024
        for x,y in enumerate(mp):
            a,b=root(x),root(y);pa[max(a,b)]=min(a,b)
    return [int(root(x)==x) for x in range(1024)]
assert len(jobs)==270 and len(seen)==31824
lines=[" ".join(map(str,(i,s,int(i in hard),*r,*(minima(r) if i in hard else []))))
       for i,(s,r,_) in enumerate(jobs)]
(p/"cases").write_text("\n".join(lines)+"\n")
runner=r'''
from pathlib import Path
import subprocess,hashlib,time,sys
p=Path(__file__).resolve().parent
ls=(p/"cases").read_text().splitlines()
which=list(map(int,sys.argv[1:])) or list(range(270))
start=time.monotonic()
for i in which:
    path=p/("proof-%03d"%i)
    if path.with_suffix(".ok").exists():continue
    data=ls[i]+"\n"
    try:
        g=subprocess.check_output([p/"cert","g",path],input=data,text=True,timeout=70).strip()
        v=subprocess.check_output([p/"cert","v",path],input=data,text=True,timeout=70).strip()
    except subprocess.TimeoutExpired:
        print("timeout",i,flush=True);continue
    assert g==v
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    path.with_suffix(".ok").write_text(g+" "+digest+"\n")
    if time.monotonic()-start>214:break
oks=sorted(p.glob("proof-*.ok"))
h=hashlib.sha256()
counts=[0,0,0]
for ok in oks:
    h.update((ok.name+" "+ok.read_text()).encode())
    for j,n in enumerate(map(int,ok.read_text().split()[:3])):counts[j]+=n
print("checked cases:",len(oks),"CARD COLOR SPLIT:",counts,"manifest SHA256:",h.hexdigest())
print("missing:",[i for i in range(270) if not (p/("proof-%03d.ok"%i)).exists()])
'''
(p/"run.py").write_text(runner)
# Check slower cases early, without exceeding this call's wall time.
order=sorted(hard)+[i for i in range(270) if i not in hard]
subprocess.run(["python",str(p/"run.py"),*map(str,order)],check=True)
```
